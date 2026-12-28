/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import Tests.Arith
import Tests.BigStep
import Tests.Blocks
import Tests.BodyLoop
import Tests.Cells
import Tests.Compiler
import Tests.Completeness
import Tests.Computability
import Tests.Converse
import Tests.Decimal
import Tests.Determinism
import Tests.Displacement
import Tests.Equivalence
import Tests.EvalWith
import Tests.Examples
import Tests.FinState
import Tests.FiveCells
import Tests.Godel
import Tests.Idioms
import Tests.IfZeroElse
import Tests.Interpreter
import Tests.Invariance
import Tests.Loader
import Tests.Loop
import Tests.Minsky
import Tests.Packing
import Tests.Parser
import Tests.Printer
import Tests.Register
import Tests.Rice
import Tests.Ring
import Tests.Row
import Tests.Runner
import Tests.Semantics
import Tests.Simulate
import Tests.State
import Tests.ThreeCells
import Tests.Trace
import Tests.Transfer
import Tests.Turing
import Tests.Unary
import Tests.Undecidable
import Tests.Universal
import Tests.WriteFree

/-!
# Test Suite Aggregator

This root test module gathers all LeanBF test modules under one import
target, making CI and local verification commands simpler.
-/
