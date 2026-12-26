import Iona.Oracle.Text

/-!
The batch oracle: `lake exe oracle` reads programs in the text form of `Iona/Oracle/Text.lean`,
one per line on stdin, and prints one verdict per line on stdout, in the same order. One process
serves a whole batch, so a differential test pays the start-up cost once.
-/

open Iona.Oracle.Text in
partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    return
  let text := (line.dropEndWhile Char.isWhitespace).toString
  if text.isEmpty then
    stdout.putStrLn "error empty line"
  else
    stdout.putStrLn (verdict text)
  -- One answer per line, sent as it is made: the driver waits for each answer before it sends
  -- the rest of a batch that depends on it.
  stdout.flush
  loop stdin stdout

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  loop stdin stdout
  stdout.flush
