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
import Iona.Core.ClosureWrap
import Iona.Core.ClosureContract
import Iona.Core.ClosureOpen
import Iona.Examples.Closure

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
import Iona.Core.Trace
import Iona.Core.TraceSound
import Iona.Store.Swap
import Iona.Core.Upd
import Iona.Core.Effects
import Iona.Core.EffectsTraced
import Iona.Store.WriteResolve
import Iona.Core.Locality
import Iona.Core.Commute
import Iona.Examples.Commute
import Iona.Core.FootprintCore
import Iona.Core.CallFootprint
import Iona.Core.StaticIndep
import Iona.Examples.StaticIndep

import Iona.Buffer.Split
import Iona.Buffer.SplitSound
import Iona.Buffer.Live
import Iona.Buffer.CoreModel
import Iona.Buffer.CoreLemmas
import Iona.Buffer.CoreSound
import Iona.Buffer.CoreExamples
import Iona.Buffer.Owned
import Iona.Buffer.Alias
import Iona.Oracle.Sound
import Iona.Oracle.Examples

import Iona.Closure.OneShot
import Iona.Closure.OneShotExamples
import Iona.Closure.HiddenRoots
import Iona.Closure.ViewCall

import Iona.Exit.EarlyExit

import Iona.Audit.Failures
import Iona.Audit.Compound

import Iona.V2.Syntax
import Iona.V2.Heap
import Iona.V2.Typing
import Iona.V2.Eval
import Iona.V2.HeapLemmas
import Iona.V2.Soundness
import Iona.V2.Resolution
