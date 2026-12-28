-- | Iona V2 core semantics: the proven unified memory model of docs/iona-semantics.md.
-- Every leaf is imported so that `lake build` checks all of them.
import Iona.V2.Syntax
import Iona.V2.Heap
import Iona.V2.Typing
import Iona.V2.Eval
import Iona.V2.HeapLemmas
import Iona.V2.Soundness
import Iona.V2.Resolution
