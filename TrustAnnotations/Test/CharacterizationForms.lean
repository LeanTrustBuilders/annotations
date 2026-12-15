module

public import TrustAnnotations
meta import TrustAnnotations

@[expose] public section

/-!
# Tests for `@[characterization]` on an equation, a membership and a predicate

The forms a library states its lemmas in, read as characterizations with no candidate: an equation
`d args = e`, possibly under a coercion to functions; a membership `x ∈ d args ↔ P x`; a predicate
`d args ↔ P`. Each is total when the definition is applied to distinct variables and nothing else is
assumed, and a membership only for a set or set-like collection. A class's operation, a numeral, logic and
notation are never the definition characterized: `IsBig n ↔ 10 ≤ n` characterizes `IsBig`, not `10` up to
`≤`. Run with `lake build TrustAnnotationsTest`.
-/

/-- A stand-in for Mathlib's sets, under Mathlib's names, as Lean core has none: a membership in it
determines the set. -/
def Set (α : Type) : Type := α → Prop

instance Set.instMembership {α : Type} : Membership α (Set α) := ⟨fun s a => s a⟩

/-- A stand-in for Mathlib's coercions to functions, under Mathlib's name. -/
class DFunLike (F : Sort _) (α : outParam (Sort _)) (β : outParam (α → Sort _)) where
  coe : F → ∀ a : α, β a

open Lean TrustAnnotations

namespace TrustAnnotations.Test.CharacterizationForms

/-! ## Equations -/

/-- `n`, capped at `c`. -/
def capped (c n : Nat) : Nat := if n ≤ c then n else c

@[characterization "the smaller of the two"]
theorem capped_eq_min (c n : Nat) : capped c n = min n c := by
  unfold capped; rw [Nat.min_def]

-- Where the property holds is recorded: on a domain, or for some arguments only, it is not total.
@[characterization] theorem capped_of_le (c n : Nat) (h : n ≤ c) : capped c n = n := by simp [capped, h]
@[characterization] theorem capped_seven (n : Nat) : capped 7 n = min n 7 := by
  unfold capped; rw [Nat.min_def]

/-- `n` doubled, defined otherwise. -/
def twice (n : Nat) : Nat := 2 * n

-- The definition on the right, with the left side not a definition to characterize (`min` is a class's
-- operation).
@[characterization] theorem add_eq_twice (n : Nat) : n + n = twice n := by unfold twice; omega

/-- A function, behind a coercion. -/
structure Hom where
  f : Nat → Nat

instance : DFunLike Hom Nat (fun _ => Nat) := ⟨Hom.f⟩

/-- Doubling, as a `Hom`. -/
def Hom.double : Hom := ⟨fun n => n + n⟩

@[characterization] theorem coe_double (n : Nat) : DFunLike.coe Hom.double n = n + n := rfl

/-! ## Memberships -/

/-- The multiples of `k`. -/
def multiples (k : Nat) : Set Nat := fun n => n % k = 0

@[characterization] theorem mem_multiples (k n : Nat) : n ∈ multiples k ↔ n % k = 0 := Iff.rfl

/-- A list, twice. -/
def dup (l : List Nat) : List Nat := l ++ l

-- The elements of a list do not determine it: not total.
@[characterization] theorem mem_dup (l : List Nat) (n : Nat) : n ∈ dup l ↔ n ∈ l := by simp [dup]

/-! ## Predicates -/

/-- At least ten. -/
def IsBig (n : Nat) : Prop := 10 ≤ n

-- `IsBig`, not the numeral `10` up to `≤`.
@[characterization] theorem isBig_iff (n : Nat) : IsBig n ↔ 10 ≤ n := Iff.rfl
@[characterization] theorem le_iff_isBig (n : Nat) : 10 ≤ n ↔ IsBig n := Iff.rfl

/-- Positive, as a class: an inductive predicate. -/
class IsPos (n : Nat) : Prop where
  pos : 0 < n

@[characterization] theorem isPos_iff (n : Nat) : IsPos n ↔ 0 < n := ⟨fun h => h.pos, fun h => ⟨h⟩⟩

/-- `IsBig` again. -/
def IsBig' (n : Nat) : Prop := IsBig n

/--
warning: the property in `TrustAnnotations.Test.CharacterizationForms.isBig_iff_isBig'` rests on `TrustAnnotations.Test.CharacterizationForms.IsBig`, through `TrustAnnotations.Test.CharacterizationForms.IsBig'`, the definition it characterizes: a property that rests on the definition pins nothing down. Set `characterization.checkNotCircular` to `false` to silence this.
-/
#guard_msgs in
@[characterization] theorem isBig_iff_isBig' (n : Nat) : IsBig n ↔ IsBig' n := Iff.rfl

-- A conclusion that is an order between a numeral and a variable characterizes nothing.
/--
error: `TrustAnnotations.Test.CharacterizationForms.ten_le` does not state a characterization. That would be an equation, `definition … = e`; an iff, `x ∈ definition … ↔ property of x`, `predicate … ↔ property` or `R x (definition …) ↔ property of x`; or a uniqueness theorem, `hypotheses on x → R x (definition …)`, where `x` is a variable of the theorem and `R` a relation applied to the two. Its statement is
  ∀ (n : Nat), IsBig n → 10 ≤ n
-/
#guard_msgs in
@[characterization] theorem ten_le (n : Nat) (h : IsBig n) : 10 ≤ n := h

/--
info: capped_eq_min: equation of capped, capped c n = min n c [Eq], property min n c, total true
capped_of_le: equation of capped, capped c n = n [Eq], property n, total false, where n ≤ c
capped_seven: equation of capped, capped 7 n = min n 7 [Eq], property min n 7, total false, only for c := 7
add_eq_twice: equation of twice, n + n = twice n [Eq], property n + n, total true
coe_double: equation of Hom.double, DFunLike.coe Hom.double n = n + n [Eq], property n + n, total true
mem_multiples: membership of multiples, candidate n, n ∈ multiples k [Membership.mem], property n % k = 0, total true
mem_dup: membership of dup, candidate n, n ∈ dup l [Membership.mem], property n ∈ l, total false
isBig_iff: predicate of IsBig, IsBig n ↔ 10 ≤ n [Iff], property 10 ≤ n, total true
le_iff_isBig: predicate of IsBig, 10 ≤ n ↔ IsBig n [Iff], property 10 ≤ n, total true
isPos_iff: predicate of IsPos, IsPos n ↔ 0 < n [Iff], property 0 < n, total true
isBig_iff_isBig': predicate of IsBig, IsBig n ↔ IsBig' n [Iff], property IsBig' n, total true
-/
#guard_msgs in
run_cmd do
  let short (n : Name) := n.replacePrefix `TrustAnnotations.Test.CharacterizationForms .anonymous
  let mut lines := #[]
  for e in charEntries (← getEnv) do
    unless (`TrustAnnotations.Test.CharacterizationForms).isPrefixOf e.declName do continue
    let c := e.conditions[0]!
    let parts := [s!"{short e.declName}: {e.form} of {short e.target}"] ++
      (if e.candidate.isEmpty then [] else [s!"candidate {e.candidate}"]) ++
      [s!"{e.relation} [{e.relationHead}]", s!"property {c.text}", s!"total {e.total}"] ++
      (if e.context.isEmpty then [] else [s!"where {", ".intercalate e.context.toList}"]) ++
      (if e.specialized.isEmpty then [] else [s!"only for {", ".intercalate e.specialized.toList}"])
    lines := lines.push (", ".intercalate parts)
  logInfo ("\n".intercalate lines.toList)

end TrustAnnotations.Test.CharacterizationForms
