//! Domain-specific ROI index parsing, normalization, covering, and disjointness.
//!
//! This module is the single shared implementation used by compile-time effect row checking
//! (`iona-core::effects` / `iona-infer`), load-time manifest verification (`iona`), and runtime
//! sandbox checks (`iona-vm`). Full compile-time evaluation of user-defined `Index` trait impls
//! arrives with roadmap Item 17 (rest).
//!
//! All matching algorithms run in linear or near-linear time with no exponential backtracking.

/// Built-in platform-agnostic index domains matching the types declared in `std.effects`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum IndexKind {
    /// Exact string equality (default / custom `Index` types until comptime eval lands).
    #[default]
    Exact,
    /// Platform-agnostic file path or glob (`*` single segment, `**` recursive).
    PathGlob,
    /// Host (exact or `*.suffix` / `*`) with optional `:port`.
    NetAddr,
    /// URL prefix `scheme://host[:port][/path]`.
    UrlPrefix,
}

impl IndexKind {
    /// Maps a standard library index type name to its built-in domain matcher.
    pub fn from_type_name(name: &str) -> Self {
        match name {
            "PathGlob" => IndexKind::PathGlob,
            "NetAddr" => IndexKind::NetAddr,
            "UrlPrefix" => IndexKind::UrlPrefix,
            _ => IndexKind::Exact,
        }
    }
}

/// Validates and canonicalizes a raw index string for `kind`.
pub fn parse_index(kind: IndexKind, raw: &str) -> Result<String, &'static str> {
    match kind {
        IndexKind::Exact => Ok(raw.to_owned()),
        IndexKind::PathGlob => normalize_path_glob(raw),
        IndexKind::NetAddr => normalize_net_addr(raw),
        IndexKind::UrlPrefix => normalize_url_prefix(raw),
    }
}

/// Whether an index literal `granted` covers `requested` under `kind`.
pub fn covers_index(kind: IndexKind, granted: &str, requested: &str) -> bool {
    match kind {
        IndexKind::Exact => granted == requested,
        IndexKind::PathGlob => path_glob_covers(granted, requested),
        IndexKind::NetAddr => net_addr_covers(granted, requested),
        IndexKind::UrlPrefix => url_prefix_covers(granted, requested),
    }
}

/// Whether two indices under `kind` are provably disjoint (for commutation / parallelism).
pub fn disjoint_index(kind: IndexKind, a: &str, b: &str) -> bool {
    match kind {
        IndexKind::Exact => a != b,
        IndexKind::PathGlob => path_glob_disjoint(a, b),
        IndexKind::NetAddr => net_addr_disjoint(a, b),
        IndexKind::UrlPrefix => url_prefix_disjoint(a, b),
    }
}

/// Parses a single ROI atom literal written in a manifest or CLI flag:
/// - `*` -> `Ok(("*", None, None))` (top effect: unrestricted)
/// - `resource.*` -> `Ok((resource, None, None))`
/// - `resource.op` -> `Ok((resource, Some(op), None))`
/// - `resource.op["index"]` -> `Ok((resource, Some(op), Some(index)))`
pub fn parse_atom_str(raw: &str) -> Result<(String, Option<String>, Option<String>), &'static str> {
    let s = raw.trim();
    if s == "*" {
        return Ok(("*".to_owned(), None, None));
    }
    let Some((resource, rest)) = s.split_once('.') else {
        return Err(
            "effect atom must be `*`, `resource.*`, `resource.op`, or `resource.op[\"index\"]`",
        );
    };
    if resource.is_empty() {
        return Err("resource name cannot be empty");
    }
    if rest == "*" {
        return Ok((resource.to_owned(), None, None));
    }
    if let Some((op, idx_part)) = rest.split_once('[') {
        if op.is_empty() {
            return Err("operation name cannot be empty");
        }
        let Some(inner) = idx_part.strip_suffix(']') else {
            return Err("expected closing `]` in effect atom index");
        };
        let inner = inner.trim();
        let Some(unquoted) = inner.strip_prefix('"').and_then(|x| x.strip_suffix('"')) else {
            return Err("effect atom index must be a double-quoted string");
        };
        Ok((
            resource.to_owned(),
            Some(op.to_owned()),
            Some(unquoted.to_owned()),
        ))
    } else {
        if rest.is_empty() {
            return Err("operation name cannot be empty");
        }
        Ok((resource.to_owned(), Some(rest.to_owned()), None))
    }
}

/// Platform-agnostic path/glob normalization: converts `\` to `/`, drops `.` and redundant `/`,
/// and collapses `seg/..` when `seg` is a literal segment.
pub fn normalize_path_glob(raw: &str) -> Result<String, &'static str> {
    if raw.is_empty() {
        return Err("path index cannot be empty");
    }
    let replaced = raw.replace('\\', "/");
    let is_abs = replaced.starts_with('/');
    let mut parts: Vec<&str> = Vec::new();
    for seg in replaced.split('/') {
        match seg {
            "" | "." => continue,
            ".." => {
                if let Some(&last) = parts.last()
                    && last != ".."
                    && last != "*"
                    && last != "**"
                {
                    parts.pop();
                } else if !is_abs {
                    parts.push("..");
                }
            }
            "**" => {
                if parts.last() != Some(&"**") {
                    parts.push("**");
                }
            }
            other => parts.push(other),
        }
    }
    if parts.is_empty() {
        return Ok(if is_abs {
            "/".to_owned()
        } else {
            ".".to_owned()
        });
    }
    let mut out = String::with_capacity(replaced.len() + 2);
    if is_abs {
        out.push('/');
    }
    for (i, part) in parts.iter().enumerate() {
        if i > 0 {
            out.push('/');
        }
        out.push_str(part);
    }
    Ok(out)
}

/// Checks whether a normalized relative path escapes upward (`..`).
pub fn path_escapes_root(normalized: &str) -> bool {
    normalized.starts_with('/')
        || normalized == ".."
        || normalized.starts_with("../")
        || normalized.contains("/../")
        || normalized.ends_with("/..")
}

/// Linear-time wildcard match for a single path segment (`*` matches 0+ chars).
fn match_segment(pattern: &str, text: &str) -> bool {
    if pattern == "*" {
        return true;
    }
    if !pattern.contains('*') {
        return pattern == text;
    }
    let p = pattern.as_bytes();
    let t = text.as_bytes();
    let (mut pi, mut ti) = (0usize, 0usize);
    let mut star_pi: Option<usize> = None;
    let mut star_ti = 0usize;
    while ti < t.len() {
        if pi < p.len() && p[pi] == t[ti] {
            pi += 1;
            ti += 1;
        } else if pi < p.len() && p[pi] == b'*' {
            star_pi = Some(pi);
            star_ti = ti;
            pi += 1;
        } else if let Some(sp) = star_pi {
            pi = sp + 1;
            star_ti += 1;
            ti = star_ti;
        } else {
            return false;
        }
    }
    while pi < p.len() && p[pi] == b'*' {
        pi += 1;
    }
    pi == p.len()
}

/// Linear-time glob match over normalized path segments (`**` matches 0+ segments).
fn match_path_segments(pat: &[&str], text: &[&str]) -> bool {
    let (mut pi, mut ti) = (0usize, 0usize);
    let mut star_pi: Option<usize> = None;
    let mut star_ti = 0usize;
    while ti < text.len() {
        if pi < pat.len() && pat[pi] == "**" {
            star_pi = Some(pi);
            star_ti = ti;
            pi += 1;
        } else if pi < pat.len() && match_segment(pat[pi], text[ti]) {
            pi += 1;
            ti += 1;
        } else if let Some(sp) = star_pi {
            pi = sp + 1;
            star_ti += 1;
            ti = star_ti;
        } else {
            return false;
        }
    }
    while pi < pat.len() && pat[pi] == "**" {
        pi += 1;
    }
    pi == pat.len()
}

fn split_normalized_path(s: &str) -> (bool, Vec<&str>) {
    if s == "/" {
        return (true, Vec::new());
    }
    if s == "." {
        return (false, Vec::new());
    }
    if let Some(rest) = s.strip_prefix('/') {
        (true, rest.split('/').collect())
    } else {
        (false, s.split('/').collect())
    }
}

fn path_glob_covers(granted_raw: &str, requested_raw: &str) -> bool {
    let Ok(granted) = normalize_path_glob(granted_raw) else {
        return false;
    };
    let Ok(requested) = normalize_path_glob(requested_raw) else {
        return false;
    };
    if granted == requested {
        return true;
    }
    let (g_abs, g_segs) = split_normalized_path(&granted);
    let (r_abs, r_segs) = split_normalized_path(&requested);
    if g_abs != r_abs {
        return false;
    }
    let g_has_glob = g_segs.iter().any(|s| s.contains('*'));
    if g_has_glob {
        // Also allow `dir/**` to cover `dir` itself? No, require matching segments except `**`
        // already matches 0 segments! So `docs/**` covers `docs` and `docs/a/b.txt`.
        return match_path_segments(&g_segs, &r_segs);
    }
    // Plain directory prefix grant: `./docs` covers `./docs/a.txt`, not `./docs2/a.txt`.
    if r_segs.len() < g_segs.len() {
        return false;
    }
    g_segs.iter().zip(r_segs.iter()).all(|(g, r)| g == r)
}

fn path_glob_disjoint(a_raw: &str, b_raw: &str) -> bool {
    let (Ok(a), Ok(b)) = (normalize_path_glob(a_raw), normalize_path_glob(b_raw)) else {
        return false;
    };
    let (a_abs, a_segs) = split_normalized_path(&a);
    let (b_abs, b_segs) = split_normalized_path(&b);
    if a_abs != b_abs {
        return true;
    }
    let a_has_glob = a_segs.iter().any(|s| s.contains('*'));
    let b_has_glob = b_segs.iter().any(|s| s.contains('*'));
    if !a_has_glob && !b_has_glob {
        return a_segs != b_segs;
    }
    // Compare literal prefix segments before the first wildcard.
    for (sa, sb) in a_segs.iter().zip(b_segs.iter()) {
        if sa.contains('*') || sb.contains('*') {
            return false;
        }
        if sa != sb {
            return true;
        }
    }
    false
}

/// Parses `host` or `host:port` (lowercasing host and validating port if present).
fn split_host_port(raw: &str) -> Result<(String, Option<u16>), &'static str> {
    if raw.is_empty() {
        return Err("network address index cannot be empty");
    }
    if let Some((host, port_str)) = raw.rsplit_once(':')
        && !host.contains(':')
    {
        if host.is_empty() {
            return Err("network address host cannot be empty");
        }
        let port: u16 = port_str
            .parse()
            .map_err(|_| "network address port must be 0..=65535")?;
        return Ok((host.to_ascii_lowercase(), Some(port)));
    }
    Ok((raw.to_ascii_lowercase(), None))
}

fn normalize_net_addr(raw: &str) -> Result<String, &'static str> {
    let (host, port) = split_host_port(raw)?;
    match port {
        Some(p) => Ok(format!("{host}:{p}")),
        None => Ok(host),
    }
}

fn host_covers(granted: &str, requested: &str) -> bool {
    if granted == "*" || granted == requested {
        return true;
    }
    if let Some(suffix) = granted.strip_prefix("*.") {
        if requested == suffix {
            return true;
        }
        if let Some(prefix) = requested.strip_suffix(suffix) {
            return prefix.ends_with('.');
        }
    }
    false
}

fn net_addr_covers(granted_raw: &str, requested_raw: &str) -> bool {
    let (Ok((gh, gp)), Ok((rh, rp))) =
        (split_host_port(granted_raw), split_host_port(requested_raw))
    else {
        return false;
    };
    let port_ok = gp.is_none() || gp == rp;
    port_ok && host_covers(&gh, &rh)
}

fn net_addr_disjoint(a_raw: &str, b_raw: &str) -> bool {
    let (Ok((ah, ap)), Ok((bh, bp))) = (split_host_port(a_raw), split_host_port(b_raw)) else {
        return false;
    };
    if let (Some(ap), Some(bp)) = (ap, bp)
        && ap != bp
    {
        return true;
    }
    !host_covers(&ah, &bh) && !host_covers(&bh, &ah)
}

fn split_url(raw: &str) -> Result<(String, String, Option<u16>, String), &'static str> {
    let Some((scheme, rest)) = raw.split_once("://") else {
        return Err("URL index must include `scheme://`");
    };
    if scheme.is_empty() {
        return Err("URL scheme cannot be empty");
    }
    let (authority, path) = match rest.split_once('/') {
        Some((a, p)) => (a, format!("/{p}")),
        None => (rest, "/".to_owned()),
    };
    let (host, port) = split_host_port(authority)?;
    let norm_path = normalize_path_glob(&path)?;
    Ok((scheme.to_ascii_lowercase(), host, port, norm_path))
}

fn normalize_url_prefix(raw: &str) -> Result<String, &'static str> {
    let (scheme, host, port, path) = split_url(raw)?;
    match port {
        Some(p) => Ok(format!("{scheme}://{host}:{p}{path}")),
        None => Ok(format!("{scheme}://{host}{path}")),
    }
}

fn url_prefix_covers(granted_raw: &str, requested_raw: &str) -> bool {
    let (Ok((gs, gh, gp, gpath)), Ok((rs, rh, rp, rpath))) =
        (split_url(granted_raw), split_url(requested_raw))
    else {
        return false;
    };
    if gs != rs {
        return false;
    }
    let port_ok = gp.is_none() || gp == rp;
    port_ok && host_covers(&gh, &rh) && path_glob_covers(&gpath, &rpath)
}

fn url_prefix_disjoint(a_raw: &str, b_raw: &str) -> bool {
    let (Ok((as_, ah, ap, apath)), Ok((bs, bh, bp, bpath))) = (split_url(a_raw), split_url(b_raw))
    else {
        return false;
    };
    if as_ != bs {
        return true;
    }
    if let (Some(ap), Some(bp)) = (ap, bp)
        && ap != bp
    {
        return true;
    }
    if !host_covers(&ah, &bh) && !host_covers(&bh, &ah) {
        return true;
    }
    path_glob_disjoint(&apath, &bpath)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn path_glob_normalization_and_covering() {
        assert_eq!(
            normalize_path_glob("./docs\\sub/../a.md").unwrap(),
            "docs/a.md"
        );
        assert_eq!(
            normalize_path_glob("/tmp//foo/./bar").unwrap(),
            "/tmp/foo/bar"
        );
        assert!(path_escapes_root("../etc/passwd"));
        assert!(path_escapes_root("a/../../etc/passwd"));
        assert!(!path_escapes_root("sub/file.txt"));

        assert!(covers_index(
            IndexKind::PathGlob,
            "./docs/**",
            "./docs/a.md"
        ));
        assert!(covers_index(
            IndexKind::PathGlob,
            "./docs/**",
            "./docs/x/y/z.md"
        ));
        assert!(covers_index(IndexKind::PathGlob, "./docs/*", "./docs/a.md"));
        assert!(!covers_index(
            IndexKind::PathGlob,
            "./docs/*",
            "./docs/x/a.md"
        ));
        assert!(covers_index(IndexKind::PathGlob, "./docs", "./docs/a.md"));
        assert!(!covers_index(IndexKind::PathGlob, "./docs", "./docs2/a.md"));
        assert!(!covers_index(
            IndexKind::PathGlob,
            "./docs/**",
            "./docs/../etc/passwd"
        ));
        assert!(disjoint_index(IndexKind::PathGlob, "./docs/**", "./src/**"));
        assert!(!disjoint_index(
            IndexKind::PathGlob,
            "./docs/**",
            "./docs/a.md"
        ));
    }

    #[test]
    fn path_glob_is_linear_on_adversarial_stars() {
        let pat = "a*a*a*a*a*a*a*a*a*a*a*a*a*b";
        let txt = "a".repeat(200);
        assert!(!match_segment(pat, &txt));
        let glob_pat = "a/**/a/**/a/**/a/**/b";
        let glob_txt = format!("a/{}c", "a/".repeat(50));
        assert!(!covers_index(IndexKind::PathGlob, glob_pat, &glob_txt));
    }

    #[test]
    fn net_addr_and_url_prefix() {
        assert!(covers_index(
            IndexKind::NetAddr,
            "*.example.com",
            "api.example.com:443"
        ));
        assert!(covers_index(
            IndexKind::NetAddr,
            "*.example.com:443",
            "api.example.com:443"
        ));
        assert!(!covers_index(
            IndexKind::NetAddr,
            "*.example.com:443",
            "api.example.com:80"
        ));
        assert!(!covers_index(
            IndexKind::NetAddr,
            "example.com",
            "badexample.com"
        ));
        assert!(disjoint_index(IndexKind::NetAddr, "a.com:80", "a.com:443"));
        assert!(disjoint_index(IndexKind::NetAddr, "a.com", "b.com"));

        assert!(covers_index(
            IndexKind::UrlPrefix,
            "https://api.example.com/v1",
            "https://api.example.com/v1/users"
        ));
        assert!(!covers_index(
            IndexKind::UrlPrefix,
            "https://api.example.com/v1",
            "http://api.example.com/v1/users"
        ));
        assert!(disjoint_index(
            IndexKind::UrlPrefix,
            "https://api.example.com/v1",
            "https://api.example.com/v2"
        ));
    }
}
