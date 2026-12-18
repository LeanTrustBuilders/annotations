module

public import TrustAnnotations
meta import TrustAnnotations

@[expose] public section

/-!
# Tests for bridges

`bridge-cone.json` holds, by hand, the old version of `double` below: `fun n => n + n`, where the
current one is `2 * n`. `bridge_import` rebuilds it as `From0.OLD.…double`, with a goal
`From0.goal.…double`; a theorem proving the goal is a bridge, and the attributes refuse a theorem
that does not state it. `bridge-cone-signature.json` holds an old `triple` of one argument, `fun n => n`,
where the current one takes two: no goal can state them equal, so `bridge_import` states none, says so,
and still rebuilds the old version. `bridge-cone-structure.json`, exported by `trust-extract
bridge-export`, holds old versions of three structures: `Pt`, whose law is a field `0 < x`, `Box`,
whose field is a `Nat`, and `Small`, whose bound is `n < 10`. `bridge-cone-literals.json` holds, by
hand, an old `magic` that is the byte array literal `b"ab"`, as the current one is.
-/

open Lean

namespace TrustAnnotations.Test.Bridge

def double (n : Nat) : Nat := 2 * n

bridge_import "TrustAnnotations/Test/bridge-cone.json"

/-- info: fun n => n + n -/
#guard_msgs in
#eval show MetaM _ from do
  let some (.defnInfo v) := (← getEnv).find? `TrustAnnotations.Test.Bridge.From0.OLD.TrustAnnotations.Test.Bridge.double
    | throwError "no old copy"
  logInfo m!"{v.value}"

@[bridge] theorem double_bridge : From0.goal.TrustAnnotations.Test.Bridge.double := by
  intro n
  unfold From0.OLD.TrustAnnotations.Test.Bridge.double double
  omega

/--
info: bridge_goal TrustAnnotations.Test.Bridge.From0.goal.TrustAnnotations.Test.Bridge.double {"from":{"commit":"0","library":"TrustAnnotations","toolchain":"test"},"of":"TrustAnnotations.Test.Bridge.double","old":"TrustAnnotations.Test.Bridge.From0.OLD.TrustAnnotations.Test.Bridge.double","oldHash":"0123456789abcdef","relation":"eq"}
bridge TrustAnnotations.Test.Bridge.double_bridge {"goal":"TrustAnnotations.Test.Bridge.From0.goal.TrustAnnotations.Test.Bridge.double"}
-/
#guard_msgs in
#eval show MetaM _ from do
  let es := (entries (← getEnv)).filter fun e => e.attr == `bridge_goal || e.attr == `bridge
  logInfo m!"{"\n".intercalate (es.toList.map fun e => s!"{e.attr} {e.decl} {e.payload}")}"

/--
error: `@[bridge]` belongs on a theorem whose type is a bridge goal, but `TrustAnnotations.Test.Bridge.notABridge` states
  2 = 2
-/
#guard_msgs in
@[bridge] theorem notABridge : 2 = 2 := rfl

/--
error: `@[bridge_refuted]` belongs on a theorem whose type is the negation of a bridge goal, but `TrustAnnotations.Test.Bridge.notARefutation` states
  ¬double 1 = 3
-/
#guard_msgs in
@[bridge_refuted] theorem notARefutation : ¬ (double 1 = 3) := by decide

def triple (a n : Nat) : Nat := a * n

/--
warning: no goal for TrustAnnotations.Test.Bridge.triple: its old and new versions have different types:
  function expected
    @From1.OLD.TrustAnnotations.Test.Bridge.triple a n
-/
#guard_msgs in
bridge_import "TrustAnnotations/Test/bridge-cone-signature.json"

/-- info: old copy true, goal false -/
#guard_msgs in
#eval show MetaM _ from do
  let env ← getEnv
  let old := env.contains `TrustAnnotations.Test.Bridge.From1.OLD.TrustAnnotations.Test.Bridge.triple
  let goal := env.contains `TrustAnnotations.Test.Bridge.From1.goal.TrustAnnotations.Test.Bridge.triple
  logInfo m!"old copy {old}, goal {goal}"

/-! Structures. `Pt` repackages its law in a class: its goal states the same data with equivalent
`Prop` fields, and `bridge_structure` proves it. `Box`'s field is an `Int` here: no goal. `Small`'s
bound is `n < 5`: the goal is stated, and `bridge_structure` cannot prove it. -/

class Pos (x : Nat) : Prop where
  pos : 0 < x

structure Pt where
  x : Nat
  pos : Pos x

structure Box where
  w : Int

structure Small where
  n : Nat
  small : n < 5

/--
warning: no goal for TrustAnnotations.Test.Bridge.Box: its old and new versions do not have the same data:
  the field w has type
    Int
  here, the old version's field w
    Nat
-/
#guard_msgs in
bridge_import "TrustAnnotations/Test/bridge-cone-structure.json"

/--
info: Pt: ∀ (x : Nat), 0 < x ↔ Pos x
---
info: Small: ∀ (n : Nat), n < 10 ↔ n < 5
-/
#guard_msgs in
#eval show MetaM _ from do
  for s in [`Pt, `Small] do
    let some (.defnInfo v) := (← getEnv).find? (`TrustAnnotations.Test.Bridge.From2.goal.TrustAnnotations.Test.Bridge ++ s)
      | throwError "no goal for {s}"
    logInfo m!"{s}: {v.value}"

-- An old copy is a structure as the new version is: projections, eta and large elimination.
/-- info: [true, true, true] -/
#guard_msgs in
#eval show MetaM _ from do
  let flags (v : InductiveVal) := [v.isImpredicative, v.isK, v.hasProjections, v.hasEta, v.hasLargeElim]
  [`Pt, `Box, `Small].mapM fun s => do
    let o ← getConstInfoInduct (`TrustAnnotations.Test.Bridge.From2.OLD.TrustAnnotations.Test.Bridge ++ s)
    let n ← getConstInfoInduct (`TrustAnnotations.Test.Bridge ++ s)
    return flags o == flags n && flags o == [false, false, true, true, true]

@[bridge] theorem pt_bridge : From2.goal.TrustAnnotations.Test.Bridge.Pt := by bridge_structure

/--
error: bridge_structure: no proof of
  n < 5
from the other version's fields
-/
#guard_msgs in
theorem small_bridge : From2.goal.TrustAnnotations.Test.Bridge.Small := by bridge_structure

/--
info: bridge_goal TrustAnnotations.Test.Bridge.From2.goal.TrustAnnotations.Test.Bridge.Pt {"from":{"commit":"2","library":"TrustAnnotations","toolchain":"test"},"of":"TrustAnnotations.Test.Bridge.Pt","old":"TrustAnnotations.Test.Bridge.From2.OLD.TrustAnnotations.Test.Bridge.Pt","oldHash":"d1f6643a61fc68ed","relation":"up-to"}
bridge_goal TrustAnnotations.Test.Bridge.From2.goal.TrustAnnotations.Test.Bridge.Small {"from":{"commit":"2","library":"TrustAnnotations","toolchain":"test"},"of":"TrustAnnotations.Test.Bridge.Small","old":"TrustAnnotations.Test.Bridge.From2.OLD.TrustAnnotations.Test.Bridge.Small","oldHash":"c60f9295a67e5a9d","relation":"up-to"}
bridge TrustAnnotations.Test.Bridge.pt_bridge {"goal":"TrustAnnotations.Test.Bridge.From2.goal.TrustAnnotations.Test.Bridge.Pt"}
-/
#guard_msgs in
#eval show MetaM _ from do
  let es := (entries (← getEnv)).filter fun e =>
    (e.attr == `bridge_goal && (`TrustAnnotations.Test.Bridge.From2).isPrefixOf e.decl) ||
    (e.attr == `bridge && e.decl == ``pt_bridge)
  logInfo m!"{"\n".intercalate (es.toList.map fun e => s!"{e.attr} {e.decl} {e.payload}")}"

/-- info: old copy true, its constructor true, its recursor true -/
#guard_msgs in
#eval show MetaM _ from do
  let env ← getEnv
  let old := `TrustAnnotations.Test.Bridge.From2.OLD.TrustAnnotations.Test.Bridge.Pt
  logInfo m!"old copy {env.contains old}, its constructor {env.contains (old ++ `mk)}, its recursor {env.contains (old ++ `rec)}"

/-! Literals: a byte array literal is rebuilt as one. -/

def magic : ByteArray := b"ab"

bridge_import "TrustAnnotations/Test/bridge-cone-literals.json"

/-- info: true -/
#guard_msgs in
#eval show MetaM _ from do
  let some (.defnInfo v) := (← getEnv).find? `TrustAnnotations.Test.Bridge.From3.OLD.TrustAnnotations.Test.Bridge.magic
    | throwError "no old copy"
  return v.value == .lit (.byteArrayVal ⟨#[97, 98]⟩)

@[bridge] theorem magic_bridge : From3.goal.TrustAnnotations.Test.Bridge.magic := by exact rfl

end TrustAnnotations.Test.Bridge
