/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Printer

/-!
# Printer Tests

Kernel re-assertions of the logarithm printer, plus concrete runs, one of them
from a tape with junk in the cells a compiled program may leave dirty.

## Main definitions

* `printStart`: A tape holding a number in cell `2`, with junk around it.
-/

namespace LeanBF.Tests

open LeanBF

example : parse ">>->>[-]<<[-[-->+<]>[-<+>]>+<<]>>." = printLog := parse_printLog

example (s : State) (h b c : Nat) :
    RunsTo (halveLoop, workState s 2 (2 * h) b c) (workState s 2 0 (b + h) c) :=
  runsTo_halveLoop s h b c

example (s : State) (k c : Nat) :
    RunsTo (logLoop, workState s 2 (2 ^ k - 1) 0 c) (workState s 2 0 0 (c + k)) :=
  runsTo_logLoop s k c

example (s : State) (x : Nat) (hptr : s.ptr = 0) (h2 : s.tape 2 = 2 ^ x)
    (h3 : s.tape 3 = 0) :
    RunsTo (printLog, s) { workState s 4 0 0 x with output := x :: s.output } :=
  runsTo_printLog s x hptr h2 h3

/-- `v` in cell `2`, cell `3` clear, and junk in cells `1`, `4` and `5`. -/
def printStart (v : Nat) : State :=
  { State.mkEmpty with
    tape := fun i =>
      if i = 1 then 6 else if i = 2 then v else if i = 4 then 3 else if i = 5 then 9 else 0 }

/-- From `8 = 2 ^ 3` the printer writes `3`, whatever cell `4` held. -/
example : (run 200 printLog (printStart 8)).map (fun s => s.output) = some [3] := by
  decide

/-- From `1 = 2 ^ 0` it writes `0`. -/
example : (run 200 printLog (printStart 1)).map (fun s => s.output) = some [0] := by
  decide

/-- Loading then printing gives the input back, through `2 ^ 3` on the tape. -/
example : (run 400 (loadPower ++ printLog) { State.mkEmpty with input := [3] }).map
    (fun s => s.output) = some [3] := by
  decide

end LeanBF.Tests
