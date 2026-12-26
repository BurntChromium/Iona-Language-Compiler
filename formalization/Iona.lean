-- | Iona core semantics: the ownership and reference model of docs/iona-semantics.md.
-- Every leaf is imported so that `lake build` checks all of them, examples included.
import Iona.Store.Basic
import Iona.Store.Typing
import Iona.Store.Lemmas
import Iona.Store.Payload
import Iona.Core.Syntax
import Iona.Core.Context
import Iona.Core.Invariant
import Iona.Core.Join
import Iona.Core.InvBelow
import Iona.Core.Typing
import Iona.Core.Eval
import Iona.Core.Row
import Iona.Core.Alias

import Iona.Core.Frame
import Iona.Core.Callee
import Iona.Core.CallEntry
import Iona.Core.CallReturn
import Iona.Core.FrameLemmas
import Iona.Core.FrameCall
import Iona.Core.FrameSoundness
import Iona.Core.RetSound
import Iona.Core.Soundness
import Iona.Examples.Store
import Iona.Examples.Core
import Iona.Examples.MatchRef
import Iona.Examples.Reborrow
import Iona.Examples.Alias
import Iona.Examples.FrameCall
import Iona.Examples.Call
import Iona.Examples.CallNested
import Iona.Examples.Return
import Iona.Examples.Join
import Iona.Examples.ReturnPayload
import Iona.Examples.Origins
