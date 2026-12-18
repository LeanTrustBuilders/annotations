module

public import TrustAnnotations.Core
public meta import TrustAnnotations.Core
public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic

@[expose] public section

/-!
# Bridges between the old and the new version of a definition

When a definition is rewritten, everything above it changes meaning hash. A **bridge** proves that
the old version equals the new one, or for a structure that the two correspond, so that what was
reviewed above it can be carried to the new version.

* `bridge_import "cone.json"` rebuilds, in the current environment, the old versions of the
  constants of a *cone* (the constants a set of old declarations needs, from where the two versions
  differ), exported from the old version by `trust-extract bridge-export`. Each old constant `c` is
  added through the kernel as `<ns>.OLD.c`, a reference to another cone constant going to its `OLD`
  copy and any other reference to the constant of the same name; a structure is added as an
  inductive type, with its constructor and recursor. For each declaration the cone marks, it adds a
  **goal** `<ns>.goal.c : Prop`: `∀ args, OLD.c args = c args` for a definition,
  `(statement of OLD.c) = (statement of c)` for a theorem, and for a structure
  `∀ params data, (old Prop fields) ↔ (new Prop fields)`: the same data fields, in the same
  positions and of the same types, and equivalent `Prop` fields (relation `up-to`). The goal
  carries a `bridge_goal` annotation with the old version's meaning hash, which a tool compares with
  the `OLD` copy's: equal hashes mean the copy is the old version itself. With the library and the
  bridges in one environment, trust-extract's `bridge.restored` facet gives each declaration above a
  proved goal its meaning hash with the goal's declaration keeping its old hash: when that is a
  review's hash, the review can be carried.
* `@[bridge]` marks a theorem whose type is a goal, `@[bridge_refuted]` one whose type is its
  negation. Both check this when applied, so a theorem cannot claim to settle a goal it does not
  state.
* `bridge_structure` proves a structure's goal when each `Prop` field of either side is one of the
  other side's, a field of one (one of a `Prop` structure, a class such as `LeftDistribClass`), or a
  `Prop` structure built from them.

The annotations are recorded in the generic extension of `TrustAnnotations.Core`, like every other.
-/

open Lean Elab Command Meta

syntax (name := bridge) (priority := high) &"bridge" : attr
syntax (name := bridge_refuted) (priority := high) &"bridge_refuted" : attr
/-- `bridge_import "file.json"`: rebuilds the old versions of a cone exported by
`trust-extract bridge-export`, and adds a goal for each declaration it marks. The path is relative to
the root of the module's package (where its lakefile is), so that the module builds as a dependency
too. -/
syntax (name := bridgeImport) "bridge_import " str : command
/-- `bridge_structure` proves a structure's bridge goal, `∀ params data, (old Prop fields) ↔ (new Prop
fields)`, when each `Prop` field of either side is one of the other side's, a field of one (one of a
`Prop` structure), or a `Prop` structure built from them. -/
syntax (name := bridgeStructure) "bridge_structure" : tactic

namespace TrustAnnotations.Bridge

/-! ## The cone file -/

/-- A name, from its components. -/
meta def decName (j : Json) : Except String Name := do
  (← j.getArr?).foldlM (init := Name.anonymous) fun n c => match c with
    | .str s => pure (n.str s)
    | .num k => pure (n.num k.mantissa.toNat)
    | _ => throw "bad name component"

/-- The levels and expressions of a cone file, decoded in order: each node refers only to earlier
ones. `map` renames the constants. -/
meta def decode (j : Json) (map : Name → Name) : Except String (Array Expr) := do
  let mut levels : Array Level := #[]
  for l in ← (← j.getObjVal? "levels").getArr? do
    let a ← l.getArr?
    let get (k : Nat) : Except String Level := do return levels[(← a[k]!.getNat?)]!
    let lv ← match ← a[0]!.getStr? with
      | "zero" => pure Level.zero
      | "succ" => do pure (Level.succ (← get 1))
      | "max" => do pure (Level.max (← get 1) (← get 2))
      | "imax" => do pure (Level.imax (← get 1) (← get 2))
      | "param" => do pure (Level.param (← decName a[1]!))
      | k => throw s!"bad level {k}"
    levels := levels.push lv
  let mut exprs : Array Expr := #[]
  for e in ← (← j.getObjVal? "exprs").getArr? do
    let a ← e.getArr?
    let get (k : Nat) : Except String Expr := do return exprs[(← a[k]!.getNat?)]!
    let bi (k : Nat) : BinderInfo := match a[k]!.getStr? with
      | .ok "i" => .implicit | .ok "s" => .strictImplicit | .ok "c" => .instImplicit | _ => .default
    let x ← match ← a[0]!.getStr? with
      | "bvar" => do pure (Expr.bvar (← a[1]!.getNat?))
      | "sort" => do pure (Expr.sort levels[(← a[1]!.getNat?)]!)
      | "const" => do
        let ls ← (← a[2]!.getArr?).mapM fun l => do return levels[(← l.getNat?)]!
        pure (Expr.const (map (← decName a[1]!)) ls.toList)
      | "app" => do pure (Expr.app (← get 1) (← get 2))
      | "lam" => do pure (Expr.lam (← decName a[1]!) (← get 3) (← get 4) (bi 2))
      | "pi" => do pure (Expr.forallE (← decName a[1]!) (← get 3) (← get 4) (bi 2))
      | "let" => do pure (Expr.letE (← decName a[1]!) (← get 2) (← get 3) (← get 4) (← a[5]!.getBool?))
      | "nat" => do pure (Expr.lit (.natVal (← a[1]!.getStr?).toNat!))
      | "str" => do pure (Expr.lit (.strVal (← a[1]!.getStr?)))
      | "bytes" => do
        let bs ← (← a[1]!.getArr?).mapM fun b => do return (← b.getNat?).toUInt8
        pure (Expr.lit (.byteArrayVal ⟨bs⟩))
      | "alias" => get 1
      | "proj" => do pure (Expr.proj (map (← decName a[1]!)) (← a[2]!.getNat?) (← get 3))
      | k => throw s!"bad expression {k}"
    exprs := exprs.push x
  return exprs

/-- One constant of a cone file. -/
structure Const where
  name : Name
  kind : String
  levelParams : List Name
  type : Expr
  value? : Option Expr
  hints : ReducibilityHints
  /-- The old version's meaning hash, recorded on its goal. -/
  oldHash : String
  /-- Whether the cone asks for a goal on it. -/
  goal : Bool
  /-- A structure's number of parameters. -/
  numParams : Nat := 0
  /-- A structure's constructor and its type. -/
  ctor? : Option (Name × Expr) := none

meta def decConst (exprs : Array Expr) (c : Json) : Except String Const := do
  let e (k : String) : Except String Expr := do return exprs[(← c.getObjValAs? Nat k)]!
  let hints := match c.getObjValD "hints" with
    | .str "opaque" => ReducibilityHints.opaque
    | .str "abbrev" => ReducibilityHints.abbrev
    | .num k => .regular k.mantissa.toNat.toUInt32
    | _ => .opaque
  let ctor? ← match c.getObjVal? "ctor" with
    | .ok k => do pure (some (← decName (← k.getObjVal? "name"), exprs[(← k.getObjValAs? Nat "type")]!))
    | .error _ => pure none
  return { name := ← decName (← c.getObjVal? "name"), kind := ← c.getObjValAs? String "kind"
           levelParams := ← (← (← c.getObjVal? "levelParams").getArr?).toList.mapM decName
           type := ← e "type", value? := (e "value").toOption, hints
           oldHash := (c.getObjValAs? String "oldHash").toOption.getD ""
           goal := (c.getObjValAs? Bool "goal").toOption.getD false
           numParams := (c.getObjValAs? Nat "numParams").toOption.getD 0, ctor? }

/-! ## Rebuilding the old versions -/

/-- The old version of the structure `c`, with constructor `ctor : ctorType`, as an inductive type
named `old c.name`. Its flags (impredicative, K-like, projections, eta, large elimination) are those
Lean's elaborator infers, which the kernel checks: the strongest it accepts. The elaborator infers
them with the type a local variable in the constructor's type. -/
meta def oldStructure (old : Name → Name) (c : Const) (ctor : Name) (ctorType : Expr) : MetaM InductiveType := do
  let type : InductiveType :=
    { name := old c.name, type := c.type, ctors := [{ name := old ctor, type := ctorType }],
      isImpredicative := false, isK := false, hasProjections := false, hasEta := false, hasLargeElim := false }
  withLocalDeclD `self c.type fun self => do
    let ctorType' := ctorType.replace fun e => if e.isConstOf (old c.name) then some self else none
    let [flagged] ← Elab.Command.inferInductiveFlags c.numParams #[self]
        [{ type with ctors := [{ name := old ctor, type := ctorType' }] }]
      | throwError "{c.name}: no flags inferred"
    return { flagged with ctors := type.ctors }

/-- The declaration that adds the old version of `c` as `old c.name`. -/
meta def oldDecl (old : Name → Name) (c : Const) : MetaM Declaration := do
  match c.kind with
  | "induct" =>
    let some (ctor, ctorType) := c.ctor? | throwError "{c.name}: no constructor"
    return .inductDecl c.levelParams c.numParams [← oldStructure old c ctor ctorType] false
  | _ =>
  let some value := c.value? | throwError "{c.name}: no value"
  match c.kind with
  | "defn" => return .defnDecl (mkDefinitionValEx (old c.name) c.levelParams c.type value c.hints .safe [old c.name])
  | "thm" => return .thmDecl ⟨⟨old c.name, c.levelParams, c.type⟩, value, [old c.name]⟩
  | k => throwError "{c.name}: cannot rebuild a {k}"

/-- `p₁ ∧ … ∧ pₙ`, `True` for none. -/
meta def mkConj (ps : Array Expr) : Expr :=
  if ps.isEmpty then mkConst ``True else ps.pop.foldr (fun p acc => mkApp2 (mkConst ``And) p acc) ps.back!

/-- The fields of the old and the new constructor's types `o` and `n` (after the parameters), the
data fields shared as `xs`: `∀ xs, (old Prop fields) ↔ (new Prop fields)`. A field must be data in
both or a proof in both, data of the same type, and no field may depend on a proof. -/
meta partial def matchFields (o n : Expr) (xs oPs nPs : Array Expr) : MetaM Expr := do
  match o, n with
  | .forallE on od ob _, .forallE nn nd nb nbi =>
    let od := od.consumeTypeAnnotations
    let nd := nd.consumeTypeAnnotations
    let op ← isProp od
    let np ← isProp nd
    if op != np then
      throwError "the field {nn} is {if np then "a proof" else "data"} here, the old version's field {on} {if op then "a proof" else "data"}"
    if np then
      if ob.hasLooseBVars || nb.hasLooseBVars then throwError "a field after {nn} depends on that proof"
      matchFields ob nb xs (oPs.push od) (nPs.push nd)
    else
      unless ← isDefEq od nd do
        throwError "the field {nn} has type{indentExpr nd}\nhere, the old version's field {on}{indentExpr od}"
      withLocalDecl nn nbi nd fun x => matchFields (ob.instantiate1 x) (nb.instantiate1 x) (xs.push x) oPs nPs
  | .forallE .., _ | _, .forallE .. => throwError "the old version and this one have different numbers of fields"
  | _, _ => mkForallFVars xs (mkApp2 (mkConst ``Iff) (mkConj oPs) (mkConj nPs))

/-- The goal for a structure: `∀ params data, (old Prop fields) ↔ (new Prop fields)`, the old and new
constructors having the same parameters, and the same data fields in the same positions. -/
meta def structureGoal (old : Name → Name) (c : Const) : MetaM Expr := do
  let some (.inductInfo nv) := (← getEnv).find? c.name | throwError "{c.name} is not an inductive type in this version"
  let some (.inductInfo ov) := (← getEnv).find? (old c.name) | throwError "no old copy of {c.name}"
  let [nctor] := nv.ctors | throwError "{c.name} has {nv.ctors.length} constructors in this version"
  unless nv.numIndices == 0 && nv.all.length == 1 && !nv.isRec do throwError "{c.name} is not a structure in this version"
  let us := nv.levelParams.map Level.param
  if ov.levelParams.length != us.length then
    throwError "{c.name} has {ov.levelParams.length} universe parameters in the old version, {us.length} here"
  if ov.numParams != nv.numParams then
    throwError "{c.name} has {ov.numParams} parameters in the old version, {nv.numParams} here"
  let oc ← getConstInfoCtor ov.ctors[0]!
  let nc ← getConstInfoCtor nctor
  let oT := oc.type.instantiateLevelParams oc.levelParams us
  let nT := nc.type.instantiateLevelParams nc.levelParams us
  forallBoundedTelescope nT nv.numParams fun ps nBody => do
    let mut oBody := oT
    for p in ps do
      let .forallE _ d b _ := oBody | throwError "the old version has fewer parameters"
      unless ← isDefEq d (← inferType p) do
        throwError "the parameter {p} has type{indentExpr (← inferType p)}\nhere, in the old version{indentExpr d}"
      oBody := b.instantiate1 p
    let g ← matchFields oBody nBody ps #[] #[]
    check g
    return g

/-- The goal for `c`: `∀ args, OLD.c args = c args` for a definition, the equality of the two
statements for a theorem. -/
meta def goalValue (old : Name → Name) (c : Const) : MetaM Expr := do
  let some info := (← getEnv).find? c.name | throwError "{c.name} is not in this version"
  let us := info.levelParams.map Level.param
  if c.levelParams.length != us.length then
    throwError "{c.name} has {c.levelParams.length} universe parameters in the old version, {us.length} here"
  if c.kind == "thm" then
    let some oinfo := (← getEnv).find? (old c.name) | throwError "no old copy of {c.name}"
    let oldType := oinfo.type.instantiateLevelParams oinfo.levelParams us
    mkEq oldType info.type
  else
    forallTelescope info.type fun xs _ => do
      let g ← mkForallFVars xs (← mkEq (mkAppN (.const (old c.name) us) xs) (mkAppN (.const c.name us) xs))
      check g
      return g

/-- A path relative to the root of the current module's package: the source file's directory, up one
directory per component of the module's name. Lake elaborates a dependency's modules from the root
of the workspace, not of the dependency. Falls back to the path as given (relative to where Lean runs). -/
meta def packagePath (p : String) : CommandElabM System.FilePath := do
  let fp : System.FilePath := p
  if fp.isAbsolute then return fp
  let mut root : System.FilePath := ← getFileName
  for _ in [0:(← getMainModule).components.length] do
    root := root.parent.getD "."
  let here := root / fp
  return if ← here.pathExists then here else fp

meta def elabBridgeImport : CommandElab := fun stx => do
  let path ← packagePath (stx[1].isStrLit?.getD "")
  let j ← match Json.parse (← IO.FS.readFile path) with
    | .ok j => pure j
    | .error e => throwError "{path}: {e}"
  let ns ← match (j.getObjValAs? String "namespace") with
    | .ok s => pure s.toName
    | .error _ => throwError "{path}: no namespace"
  let fromJ := j.getObjValD "from"
  let names : Except String (Array Name) := do
    (← j.getObjValAs? (Array Json) "consts").mapM fun c => do decName (← c.getObjVal? "name")
  let consts ← match names with
    | .ok ns => pure ns
    | .error e => throwError "{path}: {e}"
  -- a structure's constructor and recursor are renamed with it
  let blockNames : Except String (Array Name) := do
    (← j.getObjValAs? (Array Json) "consts").foldlM (init := #[]) fun acc c => do
      match c.getObjVal? "ctor" with
      | .ok k => do return acc.push (← decName (← k.getObjVal? "name")) |>.push ((← decName (← c.getObjVal? "name")).str "rec")
      | .error _ => return acc
  let blockNames ← match blockNames with
    | .ok ns => pure ns
    | .error e => throwError "{path}: {e}"
  let cone : NameSet := (consts ++ blockNames).foldl (fun s n => s.insert n) {}
  let old (n : Name) : Name := ns ++ `OLD ++ n
  let map (n : Name) : Name := if cone.contains n then old n else n
  let parsed := do
    let exprs ← decode j map
    (← j.getObjValAs? (Array Json) "consts").mapM (decConst exprs)
  let cs ← match parsed with
    | .ok cs => pure cs
    | .error e => throwError "{path}: {e}"
  -- in dependency order: each constant after the cone constants it refers to
  let refs (c : Const) : Array Name :=
    (c.type.getUsedConstants ++ (c.value?.map (·.getUsedConstants)).getD #[]).filter fun r =>
      r != old c.name && (ns ++ `OLD).isPrefixOf r
  let mut added : NameSet := {}
  let mut pending := cs
  while !pending.isEmpty do
    let isReady (c : Const) : Bool := (refs c).all fun r => added.contains r
    let ready := pending.filter isReady
    let rest := pending.filter fun c => !isReady c
    if ready.isEmpty then
      throwError "{path}: {rest.size} constants refer to cone constants that are not in the cone: {rest.map (·.name) |>.extract 0 5}"
    for c in ready do
      -- a constructor or a recursor, added with its structure
      if (← getEnv).contains (old c.name) then
        added := added.insert (old c.name)
        continue
      let decl ← tryCatch (liftTermElabM (oldDecl old c)) fun e => throwError "{path}: {e.toMessageData}"
      liftCoreM (addDecl decl)
      added := added.insert (old c.name)
    pending := rest
  -- the goals, each recorded with the old version's hash
  for c in cs.filter (·.goal) do
    let gname := ns ++ `goal ++ c.name
    let some info := (← getEnv).find? c.name
      | logWarning m!"no goal for {c.name}: it is not in this version"; continue
    -- An old and a new version of different types (arguments added, removed, reordered or retyped, other
    -- universe parameters), or two structures whose data differ: no goal can state them equal, or
    -- corresponding. That goal is left out, with Lean's error, which says where they differ; the others
    -- are still stated.
    let isStructure := c.kind == "induct"
    let value? ← tryCatch (some <$> liftTermElabM (if isStructure then structureGoal old c else goalValue old c)) fun e => do
      if isStructure then
        logWarning m!"no goal for {c.name}: its old and new versions do not have the same data:{indentD e.toMessageData}"
      else
        logWarning m!"no goal for {c.name}: its old and new versions have different types:{indentD e.toMessageData}"
      pure none
    let some value := value? | continue
    liftCoreM <| addDecl (.defnDecl (mkDefinitionValEx gname info.levelParams (.sort 0) value
      ReducibilityHints.abbrev .safe [gname]))
    let payload := Json.mkObj [("old", toJson (toString (old c.name))), ("of", toJson (toString c.name)),
      ("oldHash", toJson c.oldHash), ("relation", toJson (if isStructure then "up-to" else "eq")), ("from", fromJ)]
    liftCoreM <| addEntry { attr := `bridge_goal, decl := gname, payload := payload.compress } gname

attribute [command_elab bridgeImport] elabBridgeImport

/-! ## `@[bridge]` and `@[bridge_refuted]` -/

/-- The goal a theorem's type states: a constant carrying a `bridge_goal` annotation. -/
def goalOf (attrName : Name) (decl : Name) (type : Expr) (what := "a bridge goal") (shown := type) :
    AttrM Name := do
  let some g := type.consumeMData.constName?
    | throwError "`@[{attrName}]` belongs on a theorem whose type is {what}, but `{decl}` states{indentExpr shown}"
  unless (entriesOn (← getEnv) g).any (·.attr == `bridge_goal) do
    throwError "`{g}` is not a bridge goal (it has no `bridge_goal` annotation)"
  return g

initialize
  registerAnnotationAttribute `bridge
    "mark this theorem as proving a bridge goal: the old version of a definition equals the new one"
    fun decl _ => do
      let some info := (← getEnv).find? decl | throwError "unknown declaration `{decl}`"
      unless ← isProof info do throwError "`@[bridge]` belongs on a theorem"
      let g ← goalOf `bridge decl info.type
      return { payload := Json.mkObj [("goal", toString g)], related? := some g }

initialize
  registerAnnotationAttribute `bridge_refuted
    "mark this theorem as refuting a bridge goal: the old version differs from the new one"
    fun decl _ => do
      let some info := (← getEnv).find? decl | throwError "unknown declaration `{decl}`"
      unless ← isProof info do throwError "`@[bridge_refuted]` belongs on a theorem"
      let some negated := info.type.consumeMData.not?
        | throwError "`@[bridge_refuted]` belongs on a theorem stating `¬ goal`, but `{decl}` states{indentExpr info.type}"
      let g ← goalOf `bridge_refuted decl negated "the negation of a bridge goal" info.type
      return { payload := Json.mkObj [("goal", toString g)], related? := some g }

/-! ## `bridge_structure` -/

/-- The proofs `h` holds: itself, and if it proves a conjunction, the proofs its two sides hold. -/
meta partial def conjuncts (h : Expr) : MetaM (Array Expr) := do
  let t ← whnfR (← inferType h)
  if t.isAppOfArity ``And 2 then
    return #[h] ++ (← conjuncts (mkProj ``And 0 h)) ++ (← conjuncts (mkProj ``And 1 h))
  return #[h]

/-- The `Prop` structure (one constructor, no indices, not recursive) `t` is an instance of, with
its arguments. -/
meta def propStructure? (t : Expr) : MetaM (Option (InductiveVal × List Level × Array Expr)) := do
  let t ← whnfR t
  let .const C us := t.getAppFn | return none
  let some (.inductInfo v) := (← getEnv).find? C | return none
  unless v.ctors.length == 1 && v.numIndices == 0 && !v.isRec do return none
  unless ← isProp t do return none
  return some (v, us, t.getAppArgs)

/-- A proof of `target` from `pool`: one of them, a field of one (of a `Prop` structure), or, `depth`
times over, the constructor of a `Prop` structure applied to such proofs. -/
meta partial def fill (pool : Array Expr) (target : Expr) (depth : Nat := 1) : MetaM (Option Expr) := do
  let mut cands := pool
  for h in pool do
    if let some (v, _, _) ← propStructure? (← inferType h) then
      let ci ← getConstInfoCtor v.ctors[0]!
      for k in [0:ci.numFields] do cands := cands.push (.proj v.name k h)
  for c in cands do
    if ← isDefEq (← inferType c) target then return some c
  if depth == 0 then return none
  let some (v, us, args) ← propStructure? target | return none
  let ci ← getConstInfoCtor v.ctors[0]!
  let ps := args.extract 0 v.numParams
  let mut ty ← instantiateForall (ci.type.instantiateLevelParams ci.levelParams us) ps
  let mut fields := #[]
  for _ in [0:ci.numFields] do
    let .forallE _ dom body _ := ty | return none
    let some a ← fill pool dom.consumeTypeAnnotations (depth - 1) | return none
    fields := fields.push a
    ty := body.instantiate1 a
  return some (mkAppN (.const ci.name us) (ps ++ fields))

/-- A proof of `target`, a conjunction of `Prop` fields, from `h`, one of the other side's. -/
meta partial def proveFields (pool : Array Expr) (target : Expr) : MetaM Expr := do
  let t ← whnfR target
  if t.isAppOfArity ``And 2 then
    return mkApp4 (mkConst ``And.intro) t.appFn!.appArg! t.appArg!
      (← proveFields pool t.appFn!.appArg!) (← proveFields pool t.appArg!)
  if t.isConstOf ``True then return mkConst ``True.intro
  let some p ← fill pool t | throwError "bridge_structure: no proof of{indentExpr t}\nfrom the other version's fields"
  return p

@[tactic bridgeStructure] meta def evalBridgeStructure : Tactic.Tactic := fun _ => do
  let g ← Tactic.getMainGoal
  g.withContext do
    let t ← whnfR (← instantiateMVars (← g.getType))
    let pf ← forallTelescopeReducing t fun xs body => do
      let some (a, b) := (← whnfR body).iff? | throwError "bridge_structure: the goal is not a structure's bridge goal:{indentExpr body}"
      let mp ← withLocalDeclD `h a fun h => do mkLambdaFVars #[h] (← proveFields (← conjuncts h) b)
      let mpr ← withLocalDeclD `h b fun h => do mkLambdaFVars #[h] (← proveFields (← conjuncts h) a)
      mkLambdaFVars xs (mkApp4 (mkConst ``Iff.intro) a b mp mpr)
    g.assign pf
    Tactic.replaceMainGoal []

end TrustAnnotations.Bridge
