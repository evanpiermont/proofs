import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Clopen
import Mathlib.Tactic.Tauto
import Mathlib.Basic.Real.Basic import Mathlib.Algebra.BigOperators.Finprod import Mathlib.Algebra.Order.BigOperators.Group.Finset import Mathlib.Tactic.Linarith import Mathlib.Tactic.FieldSimp import Mathlib.Tactic.Ring import Mathlib.Tactic.Positivity import Mathlib.Data.Fintype.BigOperators

/-!
# Proposition 1 and Theorem 2 ("Actions are Savage acts")

Formalizes §1–§3 of Guerdjikova–Piermont–Quiggin together with the appendix proofs of
`prop:subalgebra` and `thm:acts` (Lemmas `algebra`, `stone`, `pointwise`, `eventmap`, `normal`,
`acts`, `paste`).

Conventions.
* `Γ ⊢ φ` is taken semantically (every model of `Γ` satisfies `φ`), which equals classical
  consequence by soundness and completeness; compactness (C) is proved from Tychonoff.
* `⊤` is a primitive formula (the paper's "fixed tautology").
* `σ_A(φ)` is handled through witnesses `σ` with `(φ ↔ σ) ∈ A`, so no choice function is needed.
* `[σ] = {ω | σ ∈ ω}` is written out inline; `S(𝒜)` appears only through `O(𝒜) = P \ S(𝒜)`.

Deviations from the written proofs (each is a shortening):
* `f_A(ω)` is defined as the unique `x` with `τ_x ∈ A + ω`, so Lemma `eventmap` (a) and the
  uniqueness of `σ_A(φ)` up to `≡_𝒜` are not needed.
-/

set_option linter.style.whitespace false
set_option linter.style.openClassical false
set_option linter.style.longLine false

open Set
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace PureSyntax

/-! ## §1.1 Language and actions -/

/-- Formulas generated from the variables `P` and `⊤` by `¬` and `∧`. -/
inductive Fml (P : Type*) where
  | var : P → Fml P
  | top : Fml P
  | neg : Fml P → Fml P
  | conj : Fml P → Fml P → Fml P

variable {P : Type*}

namespace Fml
instance : Top (Fml P) := ⟨top⟩
instance : Bot (Fml P) := ⟨neg top⟩
def disj (φ ψ : Fml P) : Fml P := neg (conj (neg φ) (neg ψ))
def imp (φ ψ : Fml P) : Fml P := neg (conj φ (neg ψ))
def iff (φ ψ : Fml P) : Fml P := conj (imp φ ψ) (imp ψ φ)
end Fml

open Fml

-- the connectives bind tighter than `∈`, so `φ ⋏ ψ ∈ A` means `(φ ⋏ ψ) ∈ A`
notation:max "∼" φ:max => Fml.neg φ
infixr:56 " ⋏ " => Fml.conj
infixr:54 " ⋎ " => Fml.disj
infixr:52 " ⇒ " => Fml.imp
infix:51 " ⇔ " => Fml.iff

/-- A world is a truth assignment. -/
abbrev World (P : Type*) := P → Bool

/-- Truth of a formula at a world. -/
def Sat (w : World P) : Fml P → Prop
  | var p => w p = true
  | top => True
  | neg φ => ¬ Sat w φ
  | conj φ ψ => Sat w φ ∧ Sat w ψ

section Sat
variable {w : World P} {φ ψ : Fml P}
@[simp] theorem sat_var {p : P} : Sat w (var p) ↔ w p = true := Iff.rfl
@[simp] theorem sat_top : Sat w (⊤ : Fml P) := trivial
@[simp] theorem sat_bot : ¬ Sat w (⊥ : Fml P) := fun h => h trivial
@[simp] theorem sat_neg : Sat w (∼φ) ↔ ¬ Sat w φ := Iff.rfl
@[simp] theorem sat_conj : Sat w (φ ⋏ ψ) ↔ Sat w φ ∧ Sat w ψ := Iff.rfl
@[simp] theorem sat_disj : Sat w (φ ⋎ ψ) ↔ Sat w φ ∨ Sat w ψ := by
  simp only [disj, sat_neg, sat_conj]; tauto
@[simp] theorem sat_imp : Sat w (φ ⇒ ψ) ↔ (Sat w φ → Sat w ψ) := by
  simp only [imp, sat_neg, sat_conj]; tauto
@[simp] theorem sat_iff : Sat w (φ ⇔ ψ) ↔ (Sat w φ ↔ Sat w ψ) := by
  simp only [Fml.iff, sat_imp, sat_conj]; tauto
end Sat

/-- Finite conjunctions and disjunctions `⋀_{i ∈ s} f i`, `⋁_{i ∈ s} f i`. -/
def bigConj {ι : Type*} (s : Finset ι) (f : ι → Fml P) : Fml P := (s.toList.map f).foldr (· ⋏ ·) ⊤
def bigDisj {ι : Type*} (s : Finset ι) (f : ι → Fml P) : Fml P := ∼(bigConj s fun i => ∼(f i))

section big
variable {ι : Type*} {w : World P} {s : Finset ι} {f : ι → Fml P}

theorem sat_foldr (l : List (Fml P)) : Sat w (l.foldr (· ⋏ ·) ⊤) ↔ ∀ φ ∈ l, Sat w φ := by
  induction l <;> simp_all

@[simp] theorem sat_bigConj : Sat w (bigConj s f) ↔ ∀ i ∈ s, Sat w (f i) := by
  simp [bigConj, sat_foldr]

@[simp] theorem sat_bigDisj : Sat w (bigDisj s f) ↔ ∃ i ∈ s, Sat w (f i) := by
  simp [bigDisj]

/-- A set containing `⊤` and closed under `∧` is closed under finite conjunctions. -/
theorem bigConj_mem {S : Set (Fml P)} (htop : ⊤ ∈ S)
    (hconj : ∀ {φ ψ}, φ ∈ S → ψ ∈ S → φ ⋏ ψ ∈ S) (hf : ∀ i ∈ s, f i ∈ S) : bigConj s f ∈ S := by
  suffices ∀ l : List (Fml P), (∀ φ ∈ l, φ ∈ S) → l.foldr (· ⋏ ·) ⊤ ∈ S from
    this _ (by simpa using hf)
  intro l hl
  induction l with
  | nil => exact htop
  | cons φ l ih => exact hconj (hl φ (by simp)) (ih fun ψ hψ => hl ψ (by simp [hψ]))
end big

/-- The models of `Γ`. -/
def Mods (Γ : Set (Fml P)) : Set (World P) := {w | ∀ γ ∈ Γ, Sat w γ}

/-- `Cn Γ = {φ : Γ ⊢ φ}`. -/
def Cn (Γ : Set (Fml P)) : Set (Fml P) := {φ | ∀ w ∈ Mods Γ, Sat w φ}

section Cn
variable {Γ Δ A B : Set (Fml P)} {φ ψ : Fml P} {w : World P}

@[simp] theorem mem_Cn : φ ∈ Cn Γ ↔ ∀ w ∈ Mods Γ, Sat w φ := Iff.rfl
theorem mem_Mods : w ∈ Mods Γ ↔ ∀ γ ∈ Γ, Sat w γ := Iff.rfl
@[simp] theorem Mods_union : Mods (Γ ∪ Δ) = Mods Γ ∩ Mods Δ := by
  ext; simp [mem_Mods, or_imp, forall_and]
@[simp] theorem Mods_singleton : Mods {φ} = {w | Sat w φ} := by ext; simp [mem_Mods]
@[simp] theorem Mods_insert : Mods (insert φ Γ) = {w | Sat w φ} ∩ Mods Γ := by ext; simp [mem_Mods]
@[simp] theorem Mods_Cn : Mods (Cn Γ) = Mods Γ := by
  ext w; exact ⟨fun h γ hγ => h γ fun _ hv => hv γ hγ, fun h φ hφ => hφ w h⟩
theorem subset_Cn : Γ ⊆ Cn Γ := fun φ hφ _ hw => hw φ hφ

/-- An *action* is a deductively closed set of formulas. -/
def IsAction (A : Set (Fml P)) : Prop := Cn A = A

theorem isAction_Cn (Γ : Set (Fml P)) : IsAction (Cn Γ) := by
  unfold IsAction; ext; simp

namespace IsAction
variable (hA : IsAction A)
include hA

theorem mem_iff : φ ∈ A ↔ ∀ w ∈ Mods A, Sat w φ :=
  ⟨fun h _ hw => hw φ h, fun h => by rw [← hA]; exact h⟩

theorem mem_of (h : ∀ w ∈ Mods A, Sat w φ) : φ ∈ A := hA.mem_iff.2 h

/-- An action is determined by its models. -/
theorem ext' (hB : IsAction B) (h : Mods A = Mods B) : A = B := by
  rw [← hA, ← hB]; simp only [Cn, h]

theorem inter (hB : IsAction B) : IsAction (A ∩ B) :=
  subset_antisymm (fun _ hφ => ⟨hA.mem_of fun w hw => hφ w fun γ hγ => hw γ hγ.1,
    hB.mem_of fun w hw => hφ w fun γ hγ => hw γ hγ.2⟩) subset_Cn

/-- (M1) -/
theorem Mods_inter (hB : IsAction B) : Mods (A ∩ B) = Mods A ∪ Mods B := by
  refine subset_antisymm (fun w hw => ?_) fun w hw γ hγ => hw.elim (· γ hγ.1) (· γ hγ.2)
  by_contra h
  simp only [mem_union, mem_Mods] at h; push Not at h
  obtain ⟨⟨α, hα, hwα⟩, β, hβ, hwβ⟩ := h
  have := hw (α ⋎ β) ⟨hA.mem_of fun v hv => by simp [hv α hα],
    hB.mem_of fun v hv => by simp [hv β hβ]⟩
  simp_all
end IsAction

/-- `A + Γ := Cn (A ∪ Γ)` and `A + φ := A + {φ}`. -/
instance : HAdd (Set (Fml P)) (Set (Fml P)) (Set (Fml P)) := ⟨fun A Γ => Cn (A ∪ Γ)⟩
instance : HAdd (Set (Fml P)) (Fml P) (Set (Fml P)) := ⟨fun A φ => Cn (A ∪ {φ})⟩

theorem isAction_plus (A Γ : Set (Fml P)) : IsAction (A + Γ) := isAction_Cn _
theorem isAction_plus_fml (A : Set (Fml P)) (φ : Fml P) : IsAction (A + φ) := isAction_Cn _
/-- (M2) -/
@[simp] theorem Mods_plus : Mods (A + Γ) = Mods A ∩ Mods Γ := Mods_Cn.trans Mods_union
@[simp] theorem Mods_plus_fml : Mods (A + φ) = Mods A ∩ {w | Sat w φ} :=
  Mods_Cn.trans (Mods_union.trans (by rw [Mods_singleton]))
@[simp] theorem mem_plus : φ ∈ A + Γ ↔ ∀ w ∈ Mods A, w ∈ Mods Γ → Sat w φ :=
  (isAction_plus A Γ).mem_iff.trans <| by simp only [Mods_plus, mem_inter_iff, and_imp]
@[simp] theorem mem_plus_fml : ψ ∈ A + φ ↔ ∀ w ∈ Mods A, Sat w φ → Sat w ψ :=
  (isAction_plus_fml A φ).mem_iff.trans <| by
    simp only [Mods_plus_fml, mem_inter_iff, mem_ofPred_eq, and_imp]

/-- The conditional action `A_φB := (A + φ) ∩ (B + ¬φ)`. -/
def condAct (A : Set (Fml P)) (φ : Fml P) (B : Set (Fml P)) : Set (Fml P) := (A + φ) ∩ (B + ∼φ)

notation:70 A:71 " ◃" φ "▹ " B:71 => condAct A φ B

theorem isAction_cond : IsAction (A ◃φ▹ B) := (isAction_plus_fml _ _).inter (isAction_plus_fml _ _)

/-- From (M1)–(M2): `Mod(A_φB) = (Mod A ∩ Mod φ) ∪ (Mod B \ Mod φ)`. -/
theorem Mods_cond : Mods (A ◃φ▹ B) = (Mods A ∩ {w | Sat w φ}) ∪ (Mods B ∩ {w | ¬ Sat w φ}) := by
  rw [condAct, (isAction_plus_fml _ _).Mods_inter (isAction_plus_fml _ _)]; simp
end Cn

/-! ## §1.2 Decision problems and events -/

/-- A decision problem: a nonempty set of consistent actions. -/
class DecisionProblem (𝒜 : Set (Set (Fml P))) : Prop where
  nonempty : 𝒜.Nonempty
  isAction : ∀ A ∈ 𝒜, IsAction A
  consistent : ∀ A ∈ 𝒜, (⊥ : Fml P) ∉ A

variable (𝒜 : Set (Set (Fml P)))

/-- The context `C_𝒜 := ⋂ 𝒜`. -/
def ctx : Set (Fml P) := ⋂₀ 𝒜

/-- The events `Σ(𝒜)`. -/
def events : Set (Fml P) := {φ | ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ◃φ▹ B ∈ 𝒜}

/-- A `C_𝒜`-subalgebra. -/
structure IsSubalgebra (Φ : Set (Fml P)) : Prop where
  ctx_subset : ctx 𝒜 ⊆ Φ
  neg_mem : ∀ {φ}, φ ∈ Φ → ∼φ ∈ Φ
  conj_mem : ∀ {φ ψ}, φ ∈ Φ → ψ ∈ Φ → φ ⋏ ψ ∈ Φ
  equiv_mem : ∀ {φ ψ}, φ ∈ Φ → (φ ⇔ ψ) ∈ ctx 𝒜 → ψ ∈ Φ

variable {𝒜} [DecisionProblem 𝒜] {A B : Set (Fml P)} {φ φ' ψ σ σ' : Fml P}

theorem isAction_of_mem (hA : A ∈ 𝒜) : IsAction A := DecisionProblem.isAction A hA
theorem ctx_subset (hA : A ∈ 𝒜) : ctx 𝒜 ⊆ A := sInter_subset_of_mem hA
theorem Mods_subset_ctx (hA : A ∈ 𝒜) : Mods A ⊆ Mods (ctx 𝒜) :=
  fun _ hw γ hγ => hw γ (ctx_subset hA hγ)

theorem isAction_ctx : IsAction (ctx 𝒜) :=
  subset_antisymm (fun _ hφ => mem_sInter.2 fun _ hA =>
    (isAction_of_mem hA).mem_of fun w hw => hφ w (Mods_subset_ctx hA hw)) subset_Cn

theorem top_mem_ctx : ⊤ ∈ ctx 𝒜 := isAction_ctx.mem_of fun _ _ => trivial

/-- Lemma `algebra` (a). -/
theorem cond_congr (hA : A ∈ 𝒜) (hB : B ∈ 𝒜) (h : (φ ⇔ φ') ∈ ctx 𝒜) :
    A ◃φ▹ B = A ◃φ'▹ B := by
  refine isAction_cond.ext' isAction_cond (ext fun w => ?_)
  have h₁ : w ∈ Mods A → _ := fun hw => sat_iff.1 (hw _ (ctx_subset hA h))
  have h₂ : w ∈ Mods B → _ := fun hw => sat_iff.1 (hw _ (ctx_subset hB h))
  simp only [Mods_cond, mem_union, mem_inter_iff, mem_ofPred_eq]; tauto

/-- Lemma `algebra` (b). -/
theorem cond_of_mem_ctx (hA : A ∈ 𝒜) (hB : B ∈ 𝒜) (h : φ ∈ ctx 𝒜) : A ◃φ▹ B = A := by
  refine isAction_cond.ext' (isAction_of_mem hA) (ext fun w => ?_)
  have h₁ : w ∈ Mods A → Sat w φ := fun hw => hw _ (ctx_subset hA h)
  have h₂ : w ∈ Mods B → Sat w φ := fun hw => hw _ (ctx_subset hB h)
  simp only [Mods_cond, mem_union, mem_inter_iff, mem_ofPred_eq]; tauto

/-- Lemma `algebra` (c). -/
theorem cond_cond : (A ◃ψ▹ B) ◃φ▹ B = A ◃(φ ⋏ ψ)▹ B :=
  isAction_cond.ext' isAction_cond <| ext fun _ => by
    simp only [Mods_cond, mem_union, mem_inter_iff, mem_ofPred_eq, sat_conj]; tauto

/-- Lemma `algebra` (d). -/
theorem cond_neg : A ◃∼φ▹ B = B ◃φ▹ A :=
  isAction_cond.ext' isAction_cond <| ext fun _ => by
    simp only [Mods_cond, mem_union, mem_inter_iff, mem_ofPred_eq, sat_neg]; tauto

/-- **Proposition 1** (`prop:subalgebra`): `Σ(𝒜)` is a `C_𝒜`-subalgebra. -/
theorem events_isSubalgebra : IsSubalgebra 𝒜 (events 𝒜) where
  ctx_subset _ hφ A hA B hB := by rwa [cond_of_mem_ctx hA hB hφ]
  neg_mem hφ A hA B hB := by rw [cond_neg]; exact hφ B hB A hA
  conj_mem hφ hψ A hA B hB := by rw [← cond_cond]; exact hφ _ (hψ A hA B hB) B hB
  equiv_mem hφ h A hA B hB := by rw [← cond_congr hA hB h]; exact hφ A hA B hB

theorem top_mem_events : ⊤ ∈ events 𝒜 := events_isSubalgebra.ctx_subset top_mem_ctx
theorem bot_mem_events : ⊥ ∈ events 𝒜 := events_isSubalgebra.neg_mem top_mem_events

theorem bigDisj_mem_events {ι : Type*} {s : Finset ι} {f : ι → Fml P}
    (hf : ∀ i ∈ s, f i ∈ events 𝒜) : bigDisj s f ∈ events 𝒜 :=
  events_isSubalgebra.neg_mem <| bigConj_mem top_mem_events events_isSubalgebra.conj_mem
    fun i hi => events_isSubalgebra.neg_mem (hf i hi)

/-! ## States -/

variable (𝒜) in
/-- A state: an ultrafilter of `Σ(𝒜)` (footnote to the definition of states). -/
structure IsState (ω : Set (Fml P)) : Prop where
  subset : ω ⊆ events 𝒜
  ctx_subset : ctx 𝒜 ⊆ ω
  bot_not_mem : ⊥ ∉ ω
  conj_mem : ∀ {φ ψ}, φ ∈ ω → ψ ∈ ω → φ ⋏ ψ ∈ ω
  mono : ∀ {φ ψ}, φ ∈ ω → ψ ∈ events 𝒜 → (φ ⇒ ψ) ∈ ctx 𝒜 → ψ ∈ ω
  total : ∀ {φ}, φ ∈ events 𝒜 → φ ∈ ω ∨ ∼φ ∈ ω

variable (𝒜) in
/-- The state space `Ω(𝒜)`. -/
def State := {ω : Set (Fml P) // IsState 𝒜 ω}

/-- The events true at a model `w` of the context form a state. -/
def worldState (w : World P) (hw : w ∈ Mods (ctx 𝒜)) : State 𝒜 :=
  ⟨{σ | σ ∈ events 𝒜 ∧ Sat w σ},
   { subset := fun _ h => h.1
     ctx_subset := fun φ h => ⟨events_isSubalgebra.ctx_subset h, hw φ h⟩
     bot_not_mem := fun h => sat_bot h.2
     conj_mem := fun h₁ h₂ => ⟨events_isSubalgebra.conj_mem h₁.1 h₂.1, h₁.2, h₂.2⟩
     mono := fun h₁ hψ hi => ⟨hψ, sat_imp.1 (hw _ hi) h₁.2⟩
     total := fun {φ} hφ => (em (Sat w φ)).imp (⟨hφ, ·⟩) (⟨events_isSubalgebra.neg_mem hφ, ·⟩) }⟩

namespace State
variable (ω : State 𝒜)

theorem top_mem : ⊤ ∈ ω.1 := ω.2.ctx_subset top_mem_ctx

theorem mono' (hφ : φ ∈ ω.1) (hψ : ψ ∈ events 𝒜) (h : ∀ w, Sat w φ → Sat w ψ) : ψ ∈ ω.1 :=
  ω.2.mono hφ hψ (isAction_ctx.mem_of fun w _ => sat_imp.2 (h w))

/-- Lemma `stone` (a). -/
theorem neg_mem_iff (hσ : σ ∈ events 𝒜) : ∼σ ∈ ω.1 ↔ σ ∉ ω.1 :=
  ⟨fun hn h => ω.2.bot_not_mem (ω.mono' (ω.2.conj_mem h hn) bot_mem_events (by simp)),
   (ω.2.total hσ).resolve_left⟩

/-- Lemma `stone` (a). -/
theorem conj_mem_iff (hσ : σ ∈ events 𝒜) (hσ' : σ' ∈ events 𝒜) :
    σ ⋏ σ' ∈ ω.1 ↔ σ ∈ ω.1 ∧ σ' ∈ ω.1 :=
  ⟨fun h => ⟨ω.mono' h hσ (by simp +contextual), ω.mono' h hσ' (by simp +contextual)⟩,
   fun h => ω.2.conj_mem h.1 h.2⟩
end State

/-- Lemma `stone` (b). -/
theorem stone_subset (hσ : σ ∈ events 𝒜) (hσ' : σ' ∈ events 𝒜) :
    (∀ ω : State 𝒜, σ ∈ ω.1 → σ' ∈ ω.1) ↔ (σ ⇒ σ') ∈ ctx 𝒜 :=
  ⟨fun h => isAction_ctx.mem_of fun w hw => sat_imp.2 fun hs => (h (worldState w hw) ⟨hσ, hs⟩).2,
   fun h ω hs => ω.2.mono hs hσ' h⟩

/-- Lemma `stone` (b), in particular. -/
theorem stone_univ : (∀ ω : State 𝒜, σ ∈ ω.1) ↔ σ ∈ ctx 𝒜 :=
  ⟨fun h => isAction_ctx.mem_of fun w hw => (h (worldState w hw)).2, fun h ω => ω.2.ctx_subset h⟩

/-! ### Compactness -/

theorem isClopen_sat (φ : Fml P) : IsClopen {w : World P | Sat w φ} := by
  induction φ with
  | var p => exact (isClopen_discrete {true}).preimage (continuous_apply p)
  | top => exact isClopen_univ
  | neg φ ih => exact ih.compl
  | conj φ ψ ih₁ ih₂ => exact ih₁.inter ih₂

theorem isCompact_Mods (Γ : Set (Fml P)) : IsCompact (Mods Γ) := by
  have : Mods Γ = ⋂ γ ∈ Γ, {w | Sat w γ} := by ext; simp [mem_Mods]
  exact (this ▸ isClosed_biInter fun γ _ => (isClopen_sat γ).isClosed).isCompact

/-- Compactness (C), in the form used: if no model of `Γ` satisfies every `φ i`, the same holds
for the `φ i` with `i` in some finite `s`. -/
theorem compactness {ι : Type*} (Γ : Set (Fml P)) (φ : ι → Fml P)
    (h : ∀ w ∈ Mods Γ, ∃ i, ¬ Sat w (φ i)) :
    ∃ s : Finset ι, ∀ w ∈ Mods Γ, ∃ i ∈ s, ¬ Sat w (φ i) := by
  obtain ⟨s, hs⟩ := (isCompact_Mods Γ).elim_finite_subfamily_closed (fun i => {w | Sat w (φ i)})
    (fun i => (isClopen_sat _).isClosed) (disjoint_left.2 fun w hw => by simpa using h w hw)
  exact ⟨s, fun w hw => by simpa using disjoint_left.1 hs hw⟩

/-- Lemma `stone` (c). -/
theorem stone_compact {ι : Type*} (σ : ι → Fml P) (h : ∀ ω : State 𝒜, ∃ i, σ i ∈ ω.1) :
    ∃ s : Finset ι, bigDisj s σ ∈ ctx 𝒜 := by
  obtain ⟨s, hs⟩ := compactness (ctx 𝒜) (fun i => ∼(σ i)) fun w hw => by
    obtain ⟨i, hi⟩ := h (worldState w hw); exact ⟨i, by simpa using hi.2⟩
  exact ⟨s, isAction_ctx.mem_of fun w hw => by simpa using hs w hw⟩

/-- Lemma `stone` (d). -/
theorem stone_deduction (hA : IsAction A) (ω : State 𝒜) :
    φ ∈ A + ω.1 ↔ ∃ γ ∈ ω.1, (γ ⇒ φ) ∈ A := by
  refine ⟨fun h => ?_, fun ⟨γ, hγ, h⟩ => mem_plus.2 fun w hw hwω => sat_imp.1 (hw _ h) (hwω γ hγ)⟩
  -- no model of `A ∪ {¬φ}` satisfies all of `ω`; take `γ := ⋀ s` for a finite `s ⊆ ω`
  obtain ⟨s, hs⟩ := compactness (A ∪ {∼φ}) (fun γ : ω.1 => γ.1) fun w hw => by
    by_contra hc; push Not at hc
    simp only [Mods_union, Mods_singleton, mem_inter_iff, mem_ofPred_eq, sat_neg] at hw
    exact hw.2 (mem_plus.1 h w hw.1 fun γ hγ => hc ⟨γ, hγ⟩)
  refine ⟨bigConj s Subtype.val, bigConj_mem ω.top_mem ω.2.conj_mem fun γ _ => γ.2,
    hA.mem_of fun w hw => sat_imp.2 fun hγ => by_contra fun hφ => ?_⟩
  obtain ⟨γ, hγs, hwγ⟩ := hs w (by simp [hw, hφ])
  exact hwγ (sat_bigConj.1 hγ γ hγs)

/-! ## Outcomes (§1.2) and acts (§2) -/

variable (𝒜) in
/-- Outcome variables `O(𝒜) = P \ S(𝒜)`. -/
def outVars : Set P := {p | var p ∉ events 𝒜}

variable (𝒜) in
/-- Outcomes `X(𝒜) = {0,1}^{O(𝒜)}`. -/
abbrev Outcome := outVars 𝒜 → Bool

variable (𝒜) in
/-- `𝒜`-acts `Ω(𝒜) → X(𝒜)`. -/
abbrev Act := State 𝒜 → Outcome 𝒜

/-- The literal `q` or `¬q`, according to `x q`. -/
def lit (x : Outcome 𝒜) (q : outVars 𝒜) : Fml P := if x q then var q.1 else ∼(var q.1)

@[simp] theorem sat_lit {w : World P} {x : Outcome 𝒜} {q : outVars 𝒜} :
    Sat w (lit x q) ↔ w q = x q := by
  unfold lit; cases x q <;> simp

/-- Measurable acts `F(𝒜)`. -/
def IsMeasurable (f : Act 𝒜) : Prop := ∀ x, ∃ σ ∈ events 𝒜, f ⁻¹' {x} = {ω | σ ∈ ω.1}

/-- `φ[x]`: each outcome variable `q` replaced by `⊤` or `⊥` according to `x q`. -/
def subst (x : Outcome 𝒜) : Fml P → Fml P
  | var p => if h : p ∈ outVars 𝒜 then (if x ⟨p, h⟩ then ⊤ else ⊥) else var p
  | top => ⊤
  | neg φ => ∼(subst x φ)
  | conj φ ψ => subst x φ ⋏ subst x ψ

/-- Lemma `normal`: `φ[x] ∈ L(S) ⊆ Σ`. -/
theorem subst_mem (x : Outcome 𝒜) (φ : Fml P) : subst x φ ∈ events 𝒜 := by
  induction φ with
  | var p =>
    unfold subst; split_ifs with h
    exacts [top_mem_events, bot_mem_events, by simpa [outVars] using h]
  | top => exact top_mem_events
  | neg φ ih => exact events_isSubalgebra.neg_mem ih
  | conj φ ψ ih₁ ih₂ => exact events_isSubalgebra.conj_mem ih₁ ih₂

/-! ## §3 Axioms -/

variable (𝒜) in
/-- **A1** Exogeneity. -/
def Exo : Prop := ∀ A ∈ 𝒜, ∀ σ ∈ events 𝒜, σ ∈ A → σ ∈ ctx 𝒜

variable (𝒜) in
/-- **A2** Determinacy. -/
def Det : Prop := ∀ A ∈ 𝒜, ∀ φ, ∃ σ ∈ events 𝒜, (φ ⇔ σ) ∈ A

variable (𝒜) in
/-- **A3** Controllability. -/
def Ctl : Prop := ∀ x : Outcome 𝒜, ∃ A ∈ 𝒜, ∀ q, lit x q ∈ A

/-! ## Appendix: Lemmas `pointwise` and `eventmap` -/

/-- A complete (consistent, deciding) set. -/
def Complete (A : Set (Fml P)) : Prop := ⊥ ∉ A ∧ ∀ φ, φ ∈ A ∨ ∼φ ∈ A

/-- Lemma `pointwise` (→). -/
theorem complete_of_exo_det (hE : Exo 𝒜) (hD : Det 𝒜) (hA : A ∈ 𝒜) (ω : State 𝒜) :
    Complete (A + ω.1) := by
  refine ⟨fun h => ?_, fun φ => ?_⟩
  · -- `⊥ ∈ A + ω` gives `ρ ∈ ω` with `¬ρ ∈ A ∩ Σ ⊆ C ⊆ ω`
    obtain ⟨ρ, hρ, h'⟩ := (stone_deduction (isAction_of_mem hA) ω).1 h
    have hnρ : ∼ρ ∈ A := (isAction_of_mem hA).mem_of fun w hw => by simpa using hw _ h'
    have hρE := ω.2.subset hρ
    exact (ω.neg_mem_iff hρE).1 (ω.2.ctx_subset (hE A hA _ (events_isSubalgebra.neg_mem hρE) hnρ)) hρ
  · -- `(φ ↔ σ) ∈ A` and `ω` decides `σ`
    obtain ⟨σ, hσ, h'⟩ := hD A hA φ
    refine (ω.2.total hσ).imp (fun hs => ?_) (fun hs => ?_) <;> refine mem_plus.2 fun w hw hwω => ?_
    · exact (sat_iff.1 (hw _ h')).2 (hwω _ hs)
    · exact fun hφ => sat_neg.1 (hwω _ hs) ((sat_iff.1 (hw _ h')).1 hφ)

/-- Lemma `pointwise` (←). -/
theorem exo_det_of_complete (h : ∀ A ∈ 𝒜, ∀ ω : State 𝒜, Complete (A + ω.1)) :
    Exo 𝒜 ∧ Det 𝒜 := by
  refine ⟨fun A hA σ hσ hσA => by_contra fun hc => ?_, fun A hA φ => ?_⟩
  · -- A1: some `ω ∌ σ`, so `σ, ¬σ ∈ A + ω`
    obtain ⟨ω, hω⟩ : ∃ ω : State 𝒜, σ ∉ ω.1 := by
      by_contra h'; push Not at h'; exact hc (stone_univ.1 h')
    have hn := (ω.2.total hσ).resolve_left hω
    exact (h A hA ω).1 (mem_plus.2 fun w hw hwω => (sat_neg.1 (hwω _ hn) (hw _ hσA)).elim)
  · -- A2: pick `γ_ω ∈ ω` deciding `φ` under `A`, take a finite subcover, and let
    -- `σ := ⋁ {γ_ω : (γ_ω → φ) ∈ A}`
    have : ∀ ω : State 𝒜, ∃ γ ∈ ω.1, (γ ⇒ φ) ∈ A ∨ (γ ⇒ ∼φ) ∈ A := fun ω => by
      rcases (h A hA ω).2 φ with h' | h' <;>
        obtain ⟨γ, hγ, h''⟩ := (stone_deduction (isAction_of_mem hA) ω).1 h'
      exacts [⟨γ, hγ, .inl h''⟩, ⟨γ, hγ, .inr h''⟩]
    choose γ hγω hγ using this
    obtain ⟨s, hs⟩ := stone_compact γ fun ω => ⟨ω, hγω ω⟩
    refine ⟨bigDisj (s.filter fun ω => (γ ω ⇒ φ) ∈ A) γ,
      bigDisj_mem_events fun ω _ => ω.2.subset (hγω ω), (isAction_of_mem hA).mem_of fun w hw => ?_⟩
    have hs' := sat_bigDisj.1 (hw _ (ctx_subset hA hs))
    simp only [sat_iff, sat_bigDisj, Finset.mem_filter]
    refine ⟨fun hφ => ?_, fun ⟨ω, ⟨_, h'⟩, hwγ⟩ => sat_imp.1 (hw _ h') hwγ⟩
    obtain ⟨ω, hωs, hwγ⟩ := hs'
    refine ⟨ω, ⟨hωs, (hγ ω).resolve_right fun h' => ?_⟩, hwγ⟩
    exact (by simpa using hw _ h' : Sat w (γ ω) → ¬ Sat w φ) hwγ hφ

/-- Lemma `pointwise`. -/
theorem pointwise : Exo 𝒜 ∧ Det 𝒜 ↔ ∀ A ∈ 𝒜, ∀ ω : State 𝒜, Complete (A + ω.1) :=
  ⟨fun h _ hA ω => complete_of_exo_det h.1 h.2 hA ω, exo_det_of_complete⟩

/-! ### Lemma `eventmap`, for a witness `σ` of `σ_A(φ)` -/

/-- Lemma `eventmap` (b). -/
theorem eventmap_mem (hE : Exo 𝒜) (hA : A ∈ 𝒜) (hσ : σ ∈ events 𝒜) (h : (φ ⇔ σ) ∈ A) :
    φ ∈ A ↔ σ ∈ ctx 𝒜 :=
  ⟨fun hφ => hE A hA σ hσ ((isAction_of_mem hA).mem_of fun _ hw => (sat_iff.1 (hw _ h)).1 (hw _ hφ)),
   fun hc => (isAction_of_mem hA).mem_of fun _ hw => (sat_iff.1 (hw _ h)).2 (hw _ (ctx_subset hA hc))⟩

/-- Lemma `eventmap` (c). -/
theorem eventmap_state (hE : Exo 𝒜) (hD : Det 𝒜) (hA : A ∈ 𝒜) (hσ : σ ∈ events 𝒜)
    (h : (φ ⇔ σ) ∈ A) (ω : State 𝒜) : σ ∈ ω.1 ↔ φ ∈ A + ω.1 := by
  refine ⟨fun hs => mem_plus.2 fun w hw hwω => (sat_iff.1 (hw _ h)).2 (hwω _ hs),
    fun hφ => by_contra fun hs => (complete_of_exo_det hE hD hA ω).1 ?_⟩
  have hn := (ω.2.total hσ).resolve_left hs
  exact mem_plus.2 fun w hw hwω =>
    (sat_neg.1 (hwω _ hn) ((sat_iff.1 (hw _ h)).1 (mem_plus.1 hφ w hw hwω))).elim

/-- `A = ⋂_ω (A + ω)`: from `eventmap` (b), (c) and `stone` (b). Used for injectivity. -/
theorem mem_iff_forall_state (hE : Exo 𝒜) (hD : Det 𝒜) (hA : A ∈ 𝒜) :
    φ ∈ A ↔ ∀ ω : State 𝒜, φ ∈ A + ω.1 := by
  obtain ⟨σ, hσ, h⟩ := hD A hA φ
  rw [eventmap_mem hE hA hσ h, ← stone_univ]
  exact forall_congr' (eventmap_state hE hD hA hσ h)

/-! ## §2 Representation (finite `O(𝒜)`); Lemmas `normal`, `acts`, `paste` -/

section Finite
variable [Fintype (outVars 𝒜)] {f g h : Act 𝒜} {w : World P}

/-- `τ_x`, the complete description of the outcome `x`. -/
def tau (x : Outcome 𝒜) : Fml P := bigConj Finset.univ (lit x)

@[simp] theorem sat_tau {x : Outcome 𝒜} : Sat w (tau x) ↔ ∀ q : outVars 𝒜, w q = x q := by simp [tau]

/-- `f` represents `A`: `f ω` is the unique outcome `x` with `τ_x ∈ A + ω`. -/
def Represents (f : Act 𝒜) (A : Set (Fml P)) : Prop :=
  ∀ ω : State 𝒜, tau (f ω) ∈ A + ω.1 ∧ ∀ y : Outcome 𝒜, tau y ∈ A + ω.1 → y = f ω

/-- An action is represented by at most one act. -/
theorem Represents.unique (hf : Represents f A) (hg : Represents g A) : f = g :=
  funext fun ω => (hg ω).2 _ (hf ω).1

/-- Distinct outcomes have jointly inconsistent descriptions. -/
theorem tau_inj {x y : Outcome 𝒜} (hB : IsAction B) (hcons : ⊥ ∉ B) (hx : tau x ∈ B)
    (hy : tau y ∈ B) : x = y := by
  obtain ⟨w, hw⟩ : (Mods B).Nonempty :=
    by_contra fun h => hcons (hB.mem_of fun w hw => (h ⟨w, hw⟩).elim)
  funext q; rw [← sat_tau.1 (hw _ hx) q, ← sat_tau.1 (hw _ hy) q]

/-- Lemma `normal`: `τ_x ⊢ φ ↔ φ[x]`. -/
theorem sat_subst {x : Outcome 𝒜} (hw : Sat w (tau x)) (φ : Fml P) :
    Sat w (subst x φ) ↔ Sat w φ := by
  induction φ with
  | var p =>
    unfold subst; split_ifs with h h' <;> try rfl
    all_goals have := sat_tau.1 hw ⟨p, h⟩; simp_all
  | top => rfl
  | neg φ ih => simp [subst, ih]
  | conj φ ψ ih₁ ih₂ => simp [subst, ih₁, ih₂]

/-- Lemma `normal`: `C + ω + τ_x` decides every formula. -/
theorem decides_ctx_tau (ω : State 𝒜) (x : Outcome 𝒜) (φ : Fml P) :
    φ ∈ ctx 𝒜 + ω.1 + tau x ∨ ∼φ ∈ ctx 𝒜 + ω.1 + tau x := by
  simp only [mem_plus_fml, Mods_plus, mem_inter_iff, and_imp]
  refine (ω.2.total (subst_mem x φ)).imp (fun h w _ hw ht => ?_) (fun h w _ hw ht => ?_) <;>
    have := hw _ h
  · exact (sat_subst ht φ).1 this
  · simpa [sat_subst ht] using this

/-- A consistent action containing a deciding set equals it. -/
theorem eq_of_decides {A B : Set (Fml P)} (hA : IsAction A) (hcons : ⊥ ∉ A) (hBA : B ⊆ A)
    (hB : ∀ φ, φ ∈ B ∨ ∼φ ∈ B) : A = B :=
  subset_antisymm (fun φ hφ => (hB φ).resolve_right fun hn =>
    hcons (hA.mem_of fun _ hw => ((hw _ (hBA hn)) (hw _ hφ)).elim)) hBA

/-- Lemma `acts` (a): exactly one `x` has `τ_x ∈ A + ω`
(equivalently, by `eventmap` (c), `σ_A(τ_x) ∈ ω`). -/
theorem acts_unique (hE : Exo 𝒜) (hD : Det 𝒜) (hA : A ∈ 𝒜) (ω : State 𝒜) :
    ∃ x : Outcome 𝒜, tau x ∈ A + ω.1 ∧ ∀ y : Outcome 𝒜, tau y ∈ A + ω.1 → y = x := by
  obtain ⟨hcons, hdec⟩ := complete_of_exo_det hE hD hA ω
  have hx : tau (fun q : outVars 𝒜 => decide (var q.1 ∈ A + ω.1)) ∈ A + ω.1 :=
    (isAction_plus _ _).mem_of fun w hw => sat_tau.2 fun q => by
      by_cases hq : var q.1 ∈ A + ω.1
      · simpa [hq] using hw _ hq
      · simpa [hq] using hw _ ((hdec _).resolve_left hq)
  exact ⟨_, hx, fun y hy => tau_inj (isAction_plus _ _) hcons hy hx⟩

/-- `C + ω + τ_{f ω} ⊆ A + ω` whenever `f` represents `A`. -/
theorem ctx_tau_subset (hA : A ∈ 𝒜) (hf : Represents f A) (ω : State 𝒜) :
    ctx 𝒜 + ω.1 + tau (f ω) ⊆ A + ω.1 := fun _ hφ =>
  mem_plus.2 fun w hw hwω => mem_plus_fml.1 hφ w (by rw [Mods_plus]; exact ⟨Mods_subset_ctx hA hw, hwω⟩)
    (mem_plus.1 (hf ω).1 w hw hwω)

/-- Lemma `acts` (b): `A + ω = C + ω + τ_{f_A(ω)}`. -/
theorem acts_plus (hE : Exo 𝒜) (hD : Det 𝒜) (hA : A ∈ 𝒜) (hf : Represents f A)
    (ω : State 𝒜) : A + ω.1 = ctx 𝒜 + ω.1 + tau (f ω) :=
  eq_of_decides (isAction_plus _ _) (complete_of_exo_det hE hD hA ω).1 (ctx_tau_subset hA hf ω)
    (decides_ctx_tau ω (f ω))

/-- Lemma `paste`. -/
theorem paste (hσ : σ ∈ events 𝒜) (hf : Represents f A) (hg : Represents g B)
    (hh : Represents h (A ◃σ▹ B)) (ω : State 𝒜) : h ω = if σ ∈ ω.1 then f ω else g ω := by
  split_ifs with hs
  · refine (hf ω).2 _ (mem_plus.2 fun w hw hwω => mem_plus.1 (hh ω).1 w ?_ hwω)
    rw [Mods_cond]; exact .inl ⟨hw, hwω _ hs⟩
  · have hn := (ω.2.total hσ).resolve_left hs
    refine (hg ω).2 _ (mem_plus.2 fun w hw hwω => mem_plus.1 (hh ω).1 w ?_ hwω)
    rw [Mods_cond]; exact .inr ⟨hw, hwω _ hn⟩

/-! ## Theorem 2 (`thm:acts`) -/

/-- (i) under A1–A2. -/
theorem exists_rep (hE : Exo 𝒜) (hD : Det 𝒜) (hA : A ∈ 𝒜) : ∃ f : Act 𝒜, Represents f A := by
  choose f hf using acts_unique hE hD hA; exact ⟨f, hf⟩

/-- (ii), "into": representing acts are measurable. -/
theorem measurable_of_rep (hE : Exo 𝒜) (hD : Det 𝒜) (hA : A ∈ 𝒜) (hf : Represents f A) :
    IsMeasurable f := fun x => by
  obtain ⟨σ, hσ, h⟩ := hD A hA (tau x)
  refine ⟨σ, hσ, ext fun ω => ?_⟩
  simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, eventmap_state hE hD hA hσ h ω]
  exact ⟨fun hx => hx ▸ (hf ω).1, fun h' => ((hf ω).2 x h').symm⟩

/-- (ii), injectivity. -/
theorem rep_inj (hE : Exo 𝒜) (hD : Det 𝒜) (hA : A ∈ 𝒜) (hB : B ∈ 𝒜) (hfA : Represents f A)
    (hfB : Represents f B) : A = B := by
  ext φ
  rw [mem_iff_forall_state hE hD hA, mem_iff_forall_state hE hD hB]
  simp only [acts_plus hE hD hA hfA, acts_plus hE hD hB hfB]

/-- (iii) constant acts. -/
theorem const_rep (hE : Exo 𝒜) (hD : Det 𝒜) (hC : Ctl 𝒜) (x : Outcome 𝒜) :
    ctx 𝒜 + tau x ∈ 𝒜 ∧ Represents (fun _ => x) (ctx 𝒜 + tau x) := by
  obtain ⟨A, hA, hlit⟩ := hC x
  have hA' := isAction_of_mem hA
  have hτ : tau x ∈ A := hA'.mem_of fun w hw => sat_tau.2 fun q => sat_lit.1 (hw _ (hlit q))
  -- `A = C + τ_x`: if `φ ∈ A` then `φ[x] ∈ A ∩ Σ ⊆ C`, and `τ_x ∧ φ[x] ⊢ φ`
  have hEq : A = ctx 𝒜 + tau x := by
    ext φ; rw [mem_plus_fml]
    refine ⟨fun hφ => ?_, fun h => hA'.mem_of fun w hw => h w (Mods_subset_ctx hA hw) (hw _ hτ)⟩
    have : subst x φ ∈ ctx 𝒜 := hE A hA _ (subst_mem x φ)
      (hA'.mem_of fun w hw => (sat_subst (hw _ hτ) φ).2 (hw _ hφ))
    exact fun w hw ht => (sat_subst ht φ).1 (hw _ this)
  rw [← hEq]
  have hτω (ω : State 𝒜) : tau x ∈ A + ω.1 := subset_Cn (mem_union_left _ hτ)
  exact ⟨hA, fun ω => ⟨hτω ω,
    fun y hy => tau_inj (isAction_plus _ _) (complete_of_exo_det hE hD hA ω).1 hy (hτω ω)⟩⟩

/-- (iv) compound acts. -/
theorem compound (hE : Exo 𝒜) (hD : Det 𝒜) (hσ : σ ∈ events 𝒜) (hA : A ∈ 𝒜) (hB : B ∈ 𝒜)
    (hf : Represents f A) (hg : Represents g B) :
    Represents (fun ω => if σ ∈ ω.1 then f ω else g ω) (A ◃σ▹ B) := by
  obtain ⟨h, hh⟩ := exists_rep hE hD (hσ A hA B hB)
  exact funext (paste hσ hf hg hh) ▸ hh

/-- (ii), surjectivity. -/
theorem rep_surj (hE : Exo 𝒜) (hD : Det 𝒜) (hC : Ctl 𝒜) (hf : IsMeasurable f) :
    ∃ A ∈ 𝒜, Represents f A := by
  -- the paper's `K_i`: by induction on `s`, some `K ∈ 𝒜` agrees with `f` on `f⁻¹(s)`;
  -- the step is `K' := (C + τ_x)_σ K` with `f⁻¹(x) = [σ]`
  have key (s : Finset (Outcome 𝒜)) : ∃ K ∈ 𝒜, ∃ g, Represents g K ∧ ∀ ω, f ω ∈ s → g ω = f ω := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨A, hA⟩ := DecisionProblem.nonempty (𝒜 := 𝒜)
      obtain ⟨g, hg⟩ := exists_rep hE hD hA
      exact ⟨A, hA, g, hg, by simp⟩
    | insert x s _ ih =>
      obtain ⟨K, hK, g, hg, hgf⟩ := ih
      obtain ⟨σ, hσ, hσf⟩ := hf x
      have hσω (ω : State 𝒜) : f ω = x ↔ σ ∈ ω.1 := Set.ext_iff.1 hσf ω
      obtain ⟨hAx, hx⟩ := const_rep hE hD hC x
      refine ⟨_, hσ _ hAx K hK, _, compound hE hD hσ hAx hK hx hg, fun ω hω => ?_⟩
      split_ifs with hs
      · exact ((hσω ω).2 hs).symm
      · exact hgf ω ((Finset.mem_insert.1 hω).resolve_left fun h => hs ((hσω ω).1 h))
  obtain ⟨K, hK, g, hg, hgf⟩ := key Finset.univ
  exact ⟨K, hK, funext (fun ω => hgf ω (Finset.mem_univ _)) ▸ hg⟩

/-- (i) alone is equivalent to A1 ∧ A2. Only (←) uses `O(𝒜) ≠ ∅`: an inconsistent `A + ω`
would contain `τ_y` for some `y ≠ f_A(ω)`. -/
theorem exists_rep_iff [Nonempty (outVars 𝒜)] :
    (∀ A ∈ 𝒜, ∃ f : Act 𝒜, Represents f A) ↔ Exo 𝒜 ∧ Det 𝒜 := by
  refine ⟨fun h1 => exo_det_of_complete fun A hA ω => ?_, fun h _ hA => exists_rep h.1 h.2 hA⟩
  obtain ⟨f, hf⟩ := h1 A hA
  -- `A + ω ⊇ C + ω + τ_{f(ω)}`, which decides every formula (Lemma `normal`)
  refine ⟨fun hbot => ?_, fun φ => (decides_ctx_tau ω (f ω) φ).imp
    (ctx_tau_subset hA hf ω ·) (ctx_tau_subset hA hf ω ·)⟩
  -- if `⊥ ∈ A + ω` then also `τ_y ∈ A + ω` for `y := ¬ f(ω) ≠ f(ω)`
  obtain ⟨q⟩ := ‹Nonempty (outVars 𝒜)›
  have := (hf ω).2 (fun q => !f ω q)
    ((isAction_plus _ _).mem_of fun w hw => (sat_bot (hw _ hbot)).elim)
  simpa using congrFun this q

/-- Under A1–A2, A3 is equivalent to surjectivity of `A ↦ f_A` onto `F(𝒜)`. -/
theorem ctl_iff_surj (hE : Exo 𝒜) (hD : Det 𝒜) :
    Ctl 𝒜 ↔ ∀ f : Act 𝒜, IsMeasurable f → ∃ A ∈ 𝒜, Represents f A := by
  refine ⟨fun hC _ hf => rep_surj hE hD hC hf, fun h x => ?_⟩
  -- the constant act `x` is measurable: its fibres are `[⊤] = Ω` and `[⊥] = ∅`
  have hmeas : IsMeasurable (fun _ : State 𝒜 => x) := fun y => by
    by_cases hy : x = y
    · exact ⟨⊤, top_mem_events, by ext ω; simp [hy, ω.top_mem]⟩
    · exact ⟨⊥, bot_mem_events, by ext ω; simp [hy, ω.2.bot_not_mem]⟩
  obtain ⟨A, hA, hfA⟩ := h _ hmeas
  have hτ : tau x ∈ A := (mem_iff_forall_state hE hD hA).2 fun ω => (hfA ω).1
  exact ⟨A, hA, fun q => (isAction_of_mem hA).mem_of fun w hw =>
    sat_lit.2 (sat_tau.1 (hw _ hτ) q)⟩

/-- **Theorem 2** (`thm:acts`), (i)–(ii); (iii) is `const_rep`, (iv) is `compound`.
Clause (ii), "`A ↦ f_A` is a bijection from `𝒜` onto `F(𝒜)`", is stated as: every representing
act is measurable, and every measurable act represents exactly one action of `𝒜`
(with `Represents.unique`, this is the bijection). -/
theorem actions_are_acts [Nonempty (outVars 𝒜)] :
    Exo 𝒜 ∧ Det 𝒜 ∧ Ctl 𝒜 ↔
      (∀ A ∈ 𝒜, ∃ f : Act 𝒜, Represents f A) ∧
      (∀ A ∈ 𝒜, ∀ f : Act 𝒜, Represents f A → IsMeasurable f) ∧
      (∀ f : Act 𝒜, IsMeasurable f → ∃! A, A ∈ 𝒜 ∧ Represents f A) := by
  constructor
  · rintro ⟨hE, hD, hC⟩
    refine ⟨exists_rep_iff.2 ⟨hE, hD⟩, fun A hA f hf => measurable_of_rep hE hD hA hf,
      fun f hf => ?_⟩
    obtain ⟨A, hA, hfA⟩ := (ctl_iff_surj hE hD).1 hC f hf
    exact ⟨A, ⟨hA, hfA⟩, fun B ⟨hB, hfB⟩ => rep_inj hE hD hB hA hfB hfA⟩
  · rintro ⟨h1, -, h2⟩
    obtain ⟨hE, hD⟩ := exists_rep_iff.1 h1
    exact ⟨hE, hD, (ctl_iff_surj hE hD).2 fun f hf => (h2 f hf).exists⟩

end Finite

end PureSyntax

/-!
# Theorem 3 ("Subjective expected utility")

Formalizes §4 together with the appendix proof of `thm:seu`: Lemmas `canon`, `fine`, `local`,
`update`, `sep`, `additive`, Steps 1–4 of sufficiency, uniqueness and necessity.

**Kopylov's theorem is assumed, not proved.** Kopylov (2007, Theorem 3.1), specialized to an
algebra of risky events and finitely many outcomes, is stated as the `Prop` `Kopylov.Theorem31`;
`thm:seu` (`PureSyntax.seu`, `PureSyntax.seu_unique`) is proved under the hypothesis
`hK : Kopylov.Theorem31`. A later formalization of Kopylov's theorem discharges `hK`.

Conventions.
* The primitive is `pref : Set (Set (Fml P)) → Set (Fml P) → Set (Fml P) → Prop`, with
  `pref 𝒜 A B` read `A ≿_𝒜 B`; `𝒜 ∈ 𝔇` is the class `InD 𝒜`, which includes A1–A3.
* `⊢ φ` is `∀ w, Sat w φ`; "consistent" is "has a model".
* `μ(· | C)`, `μ_𝒜` and `f_A` are defined with choice (`condProb`, `muA`, `actOf`) and shown to agree
  with the paper's (`condProb_eq`, `muA_eq`, `represents_actOf`); the constant action `x` is
  `C_𝒜 + {literals of x}` (`cst`), which is `C_𝒜 + τ_x` (`cst_eq_tau`).

Deviations from the written proof (each is a reformulation, not a change of argument):
* After Lemma `canon` (b), every problem is handled in canonical form `𝒜(κ, Q)`, with
  `⟨κ, σ⟩ = gen κ Q σ`. An outcome of `𝒜(κ, Q)` is written as the set `T ⊆ Q` of variables it
  makes true, so local utilities are functions `Finset P → ℝ` and `σ_A(τ_x)` is `evt Q σ T`.
* In Lemma `local`, Kopylov's theorem is applied with the models of `κ` as states and
  `{[ψ] : ψ ∈ L(V)}` as risky events, rather than with `Ω(𝒜)`; the sub-algebras `Φ` of the paper
  are the sub-languages `L(V)`, `V ⊆ P \ Q`.
* Representations are not chosen once and for all: `IsRep pref κ Q u p` says that `(u, p)`
  is a representation of `𝒜(κ, Q)` as in Lemma `local`, and the lemmas are stated for any such pair.
-/

/-! ## Kopylov (2007), Theorem 3.1 — statement only -/

namespace Kopylov

universe u v

section Defs
variable {S : Type u} {X : Type v}

/-- An algebra of subsets of `S`. -/
structure IsAlgebra (R : Set (Set S)) : Prop where
  univ_mem : univ ∈ R
  compl_mem : ∀ E ∈ R, Eᶜ ∈ R
  union_mem : ∀ E ∈ R, ∀ F ∈ R, E ∪ F ∈ R

/-- A risky act: an `R`-measurable map `S → X`. -/
def IsAct (R : Set (Set S)) (f : S → X) : Prop := ∀ x, f ⁻¹' {x} ∈ R

/-- The composite act `f E h`: `f` on `E`, `h` off `E`. -/
def mix (f : S → X) (E : Set S) (h : S → X) : S → X := fun s => if s ∈ E then f s else h s

/-- A grand partition: finitely many pairwise disjoint events of `R` covering `S`. -/
def IsPartition (R : Set (Set S)) {n : ℕ} (E : Fin n → Set S) : Prop :=
  (∀ i, E i ∈ R) ∧ (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧ ∀ s, ∃ i, s ∈ E i

variable (R : Set (Set S)) (pref : (S → X) → (S → X) → Prop)

/-- The asymmetric part `≻` of `pref`. -/
def Strict (f g : S → X) : Prop := pref f g ∧ ¬ pref g f

/-- Axioms P1(R)–P6(R). -/
structure Axioms : Prop where
  /-- P1(R): `≿` is complete and transitive on risky acts. -/
  total : ∀ f g, IsAct R f → IsAct R g → pref f g ∨ pref g f
  trans : ∀ f g h, IsAct R f → IsAct R g → IsAct R h → pref f g → pref g h → pref f h
  /-- P2(R) -/
  sure_thing : ∀ E ∈ R, ∀ f g, IsAct R f → IsAct R g → ∀ x y : X,
    pref (mix f E fun _ => x) (mix g E fun _ => x) → pref (mix f E fun _ => y) (mix g E fun _ => y)
  /-- P3(R) -/
  monotone : ∀ E ∈ R,
    (∀ x y : X, ∀ h, IsAct R h →
      (pref (fun _ => x) (fun _ => y) ↔ pref (mix (fun _ => x) E h) (mix (fun _ => y) E h))) ∨
    (∀ x y : X, ∀ h, IsAct R h → pref (mix (fun _ => x) E h) (mix (fun _ => y) E h))
  /-- P4(R) -/
  likelihood : ∀ E ∈ R, ∀ F ∈ R, ∀ x x' z z' : X,
    Strict pref (fun _ => x) (fun _ => x') → Strict pref (fun _ => z) (fun _ => z') →
    pref (mix (fun _ => x) E fun _ => x') (mix (fun _ => x) F fun _ => x') →
    pref (mix (fun _ => z) E fun _ => z') (mix (fun _ => z) F fun _ => z')
  /-- P5(R) -/
  nontrivial : ∃ x x' : X, Strict pref (fun _ => x) (fun _ => x')
  /-- P6(R) -/
  fine : ∀ x : X, ∀ f g, IsAct R f → IsAct R g → Strict pref f g →
    ∃ (n : ℕ) (E : Fin n → Set S), IsPartition R E ∧
      ∀ i, Strict pref (mix (fun _ => x) (E i) f) g ∧ Strict pref f (mix (fun _ => x) (E i) g)

/-- A (finitely additive) probability measure on `R`. -/
structure IsProb (p : Set S → ℝ) : Prop where
  nonneg : ∀ E ∈ R, 0 ≤ p E
  univ : p univ = 1
  add : ∀ E ∈ R, ∀ F ∈ R, Disjoint E F → p (E ∪ F) = p E + p F

/-- `p` is finely ranged. -/
def FinelyRanged (p : Set S → ℝ) : Prop :=
  ∀ ε > 0, ∃ (n : ℕ) (E : Fin n → Set S), IsPartition R E ∧ ∀ i, p (E i) < ε

/-- Expected utility `∑ₓ u(x) p(f⁻¹(x))`. -/
def EU [Fintype X] (u : X → ℝ) (p : Set S → ℝ) (f : S → X) : ℝ := ∑ x, u x * p (f ⁻¹' {x})

/-- `(u, p)` represents `pref` on risky acts by expected utility. -/
def Represents [Fintype X] (u : X → ℝ) (p : Set S → ℝ) : Prop :=
  ∀ f g, IsAct R f → IsAct R g → (pref f g ↔ EU u p g ≤ EU u p f)

end Defs

/-- **Kopylov (2007), Theorem 3.1**, for an algebra `R` of risky events and finitely many
outcomes: P1(R)–P6(R) hold iff `≿` has an expected utility representation with a non-constant
utility and a finely ranged probability; in any two such representations the probabilities agree
on `R` and the utilities are positive affine transformations of each other. -/
def Theorem31 : Prop :=
  ∀ (S : Type u) (X : Type v) [Fintype X] (R : Set (Set S)) (pref : (S → X) → (S → X) → Prop),
    IsAlgebra R →
    (Axioms R pref ↔ ∃ (u : X → ℝ) (p : Set S → ℝ),
        (∃ x y, u x ≠ u y) ∧ IsProb R p ∧ FinelyRanged R p ∧ Represents R pref u p) ∧
    ∀ (u u' : X → ℝ) (p p' : Set S → ℝ), (∃ x y, u x ≠ u y) → (∃ x y, u' x ≠ u' y) →
      IsProb R p → FinelyRanged R p → IsProb R p' → FinelyRanged R p' →
      Represents R pref u p → Represents R pref u' p' →
      (∀ E ∈ R, p' E = p E) ∧ ∃ a b : ℝ, 0 < a ∧ ∀ x, u' x = a * u x + b

/-! An abstract consequence of P1(R) and P3(R), used to verify P5(R). -/

section
variable {S X : Type*} {R : Set (Set S)} {pref : (S → X) → (S → X) → Prop}

theorem IsAlgebra.inter_mem (hR : IsAlgebra R) {E F : Set S} (hE : E ∈ R) (hF : F ∈ R) : E ∩ F ∈ R := by
  have := hR.compl_mem _ (hR.union_mem _ (hR.compl_mem _ hE) _ (hR.compl_mem _ hF))
  rwa [compl_union, compl_compl, compl_compl] at this

theorem isAct_mix (hR : IsAlgebra R) {f h : S → X} {E : Set S} (hf : IsAct R f) (hE : E ∈ R)
    (hh : IsAct R h) : IsAct R (mix f E h) := fun x => by
  have : mix f E h ⁻¹' {x} = (E ∩ f ⁻¹' {x}) ∪ (Eᶜ ∩ h ⁻¹' {x}) := by
    ext s; by_cases hs : s ∈ E <;> simp [mix, hs]
  rw [this]; exact hR.union_mem _ (hR.inter_mem hE (hf x)) _ (hR.inter_mem (hR.compl_mem _ hE) (hh x))

theorem isAct_const (hR : IsAlgebra R) (x : X) : IsAct R (fun _ : S => x) := fun y => by
  by_cases h : x = y
  · subst h
    have : (fun _ : S => x) ⁻¹' {x} = univ := by ext; simp
    rw [this]; exact hR.univ_mem
  · have : (fun _ : S => x) ⁻¹' {y} = ∅ := by ext; simp [h]
    rw [this]; have := hR.compl_mem _ hR.univ_mem; rwa [compl_univ] at this

/-- Under P1(R) and P3(R), a strict preference between two acts yields one between two constant
acts (P5(R)). -/
theorem nontrivial_of [Finite X] (hR : IsAlgebra R)
    (htot : ∀ f g, IsAct R f → IsAct R g → pref f g ∨ pref g f)
    (htrans : ∀ f g h, IsAct R f → IsAct R g → IsAct R h → pref f g → pref g h → pref f h)
    (hmono : ∀ E ∈ R,
      (∀ x y : X, ∀ h, IsAct R h →
        (pref (fun _ => x) (fun _ => y) ↔ pref (mix (fun _ => x) E h) (mix (fun _ => y) E h))) ∨
      (∀ x y : X, ∀ h, IsAct R h → pref (mix (fun _ => x) E h) (mix (fun _ => y) E h)))
    {f g : S → X} (hf : IsAct R f) (hg : IsAct R g) (hfg : Strict pref f g) :
    ∃ x x' : X, Strict pref (fun _ => x) (fun _ => x') := by
  have := Fintype.ofFinite X
  by_contra hcon
  push Not at hcon
  by_cases hS : Nonempty S
  swap
  · have : f = g := funext fun s => (hS ⟨s⟩).elim
    subst this; exact hfg.2 hfg.1
  obtain ⟨s₀⟩ := hS
  have hind : ∀ x y : X, pref (fun _ => x) (fun _ => y) := fun x y => by
    rcases htot _ _ (isAct_const hR x) (isAct_const hR y) with h | h
    · exact h
    · by_contra h'; exact hcon y x ⟨h, h'⟩
  have hchg : ∀ E ∈ R, ∀ x y : X, ∀ h, IsAct R h →
      pref (mix (fun _ => x) E h) (mix (fun _ => y) E h) := by
    intro E hE x y h hh
    rcases hmono E hE with H | H
    · exact (H x y h hh).1 (hind x y)
    · exact H x y h hh
  have hrefl : ∀ k, IsAct R k → pref k k := fun k hk => (htot k k hk hk).elim id id
  -- every act is indifferent to the constant act `x₀`
  have key : ∀ k, IsAct R k → ∀ x₀ : X, pref k (fun _ => x₀) ∧ pref (fun _ => x₀) k := by
    intro k hk x₀
    have : ∀ s : Finset X, ∃ k', IsAct R k' ∧ (∀ w, k w ∈ s → k' w = x₀) ∧
        (∀ w, k w ∉ s → k' w = k w) ∧ pref k k' ∧ pref k' k := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨k, hk, by simp, fun _ _ => rfl, hrefl k hk, hrefl k hk⟩
      | insert x s hxs ih =>
        obtain ⟨k', hk', h₁, h₂, h₃, h₄⟩ := ih
        have hE : k ⁻¹' {x} ∈ R := hk x
        refine ⟨mix (fun _ => x₀) (k ⁻¹' {x}) k', isAct_mix hR (isAct_const hR x₀) hE hk', ?_, ?_, ?_⟩
        · intro w hw
          by_cases hwx : k w = x
          · simp [mix, hwx]
          · simp only [mix, mem_preimage, mem_singleton_iff, hwx, ite_false]
            exact h₁ w ((Finset.mem_insert.1 hw).resolve_left hwx)
        · intro w hw
          have hwx : k w ≠ x := fun e => hw (e ▸ Finset.mem_insert_self x s)
          simp only [mix, mem_preimage, mem_singleton_iff, hwx, ite_false]
          exact h₂ w fun h => hw (Finset.mem_insert_of_mem h)
        · have hk'eq : k' = mix (fun _ => x) (k ⁻¹' {x}) k' := funext fun w => by
            by_cases hwx : k w = x
            · simp only [mix, mem_preimage, mem_singleton_iff, hwx, ite_true]
              rw [h₂ w (by rw [hwx]; exact hxs), hwx]
            · simp [mix, hwx]
          have hm := isAct_mix hR (isAct_const hR x₀) hE hk'
          have a₁ := hchg _ hE x x₀ k' hk'
          have a₂ := hchg _ hE x₀ x k' hk'
          rw [← hk'eq] at a₁ a₂
          exact ⟨htrans _ _ _ hk hk' hm h₃ a₁, htrans _ _ _ hm hk' hk a₂ h₄⟩
    obtain ⟨k', -, h₁, -, h₃, h₄⟩ := this Finset.univ
    have : k' = fun _ => x₀ := funext fun w => h₁ w (Finset.mem_univ _)
    subst this; exact ⟨h₃, h₄⟩
  have hf' := key f hf (f s₀)
  have hg' := key g hg (f s₀)
  exact hfg.2 (htrans _ _ _ hg (isAct_const hR _) hf hg'.1 hf'.2)

end

end Kopylov

namespace PureSyntax

universe u

variable {P : Type u}

open Fml

/-! ## §4 Subjective expected utility: definitions -/

/-- `φ ∈ L(V)`: every variable of `φ` lies in `V`. -/
def InL (V : Set P) : Fml P → Prop
  | var p => p ∈ V
  | top => True
  | neg φ => InL V φ
  | conj φ ψ => InL V φ ∧ InL V ψ

/-- The domain `𝔇`: decision problems with finitely many, but some, outcome variables and a
finitely axiomatized context; by the standing assumption they satisfy A1–A3. -/
class InD (𝒜 : Set (Set (Fml P))) : Prop extends DecisionProblem 𝒜 where
  fin : (outVars 𝒜).Finite
  ne : (outVars 𝒜).Nonempty
  finAx : ∃ κ : Fml P, ctx 𝒜 = Cn {κ}
  exo : Exo 𝒜
  det : Det 𝒜
  ctl : Ctl 𝒜

/-- `μ` is a probability on `L` (`⊢` is semantic consequence, as in §1). -/
structure IsProbability (μ : Fml P → ℝ) : Prop where
  nonneg : ∀ φ, 0 ≤ μ φ
  le_one : ∀ φ, μ φ ≤ 1
  top : μ ⊤ = 1
  congr : ∀ φ ψ, (∀ w, Sat w (φ ⇔ ψ)) → μ φ = μ ψ
  add : ∀ φ ψ, (∀ w, Sat w ∼(φ ⋏ ψ)) → μ (φ ⋎ ψ) = μ φ + μ ψ

/-- `μ` has full support. -/
def FullSupport (μ : Fml P → ℝ) : Prop := ∀ φ, (∃ w, Sat w φ) → 0 < μ φ

/-- `μ` is finely ranged. -/
def FinelyRanged (μ : Fml P → ℝ) : Prop :=
  ∀ ε > 0, ∃ (n : ℕ) (φ : Fin n → Fml P), (∀ w, Sat w (bigDisj Finset.univ φ)) ∧
    (∀ i j, i ≠ j → ∀ w, Sat w ∼(φ i ⋏ φ j)) ∧ ∀ i, μ (φ i) < ε

/-- `μ(φ | C) := μ(φ ∧ κ)/μ(κ)` for `C = Cn(κ)`; it does not depend on the choice of `κ`
(`condProb_eq`). -/
def condProb (μ : Fml P → ℝ) (C : Set (Fml P)) (φ : Fml P) : ℝ :=
  if h : ∃ κ : Fml P, C = Cn {κ} then μ (φ ⋏ h.choose) / μ h.choose else 0

section Rep
variable (𝒜 : Set (Set (Fml P))) [DecisionProblem 𝒜]

/-- `μ_𝒜([σ]) := μ(σ | C_𝒜)` for `σ ∈ Σ(𝒜)`; well defined by Lemma `stone` (b) (`muA_eq`). -/
def muA (μ : Fml P → ℝ) (E : Set (State 𝒜)) : ℝ :=
  if h : ∃ σ ∈ events 𝒜, E = {ω | σ ∈ ω.1} then condProb μ (ctx 𝒜) h.choose else 0

/-- `f_A`: the outcome makes `q` true at `ω` iff `q ∈ A + ω`. Under A1–A2 this is the act
representing `A` (`represents_actOf`). -/
def actOf (A : Set (Fml P)) : Act 𝒜 := fun ω q => decide (var q.1 ∈ A + ω.1)

/-- `u(x) := ∑_{q ∈ O(𝒜)} x(q) u(q)`. -/
def uOut (u : P → ℝ) (x : Outcome 𝒜) : ℝ := ∑ᶠ q : outVars 𝒜, if x q then u q.1 else 0

/-- `∫_{Ω(𝒜)} u(f_A) dμ_𝒜 := ∑_{x ∈ X(𝒜)} u(x) μ_𝒜(f_A⁻¹(x))`, equation (★). -/
def SEU (u : P → ℝ) (μ : Fml P → ℝ) (A : Set (Fml P)) : ℝ :=
  ∑ᶠ x : Outcome 𝒜, uOut 𝒜 u x * muA 𝒜 μ (actOf 𝒜 A ⁻¹' {x})

/-- The constant action `x := C_𝒜 + τ_x` (with the literals of `x`, whose conjunction is `τ_x`). -/
def cst (x : Outcome 𝒜) : Set (Fml P) := ctx 𝒜 + range (lit x)

end Rep

/-- `𝒜 + σ := {A + σ : A ∈ 𝒜}`. -/
def learn (𝒜 : Set (Set (Fml P))) (σ : Fml P) : Set (Set (Fml P)) := (fun A => A + σ) '' 𝒜

/-- `A` is axiomatized in `L(V)`. -/
def AxIn (V : Set P) (A : Set (Fml P)) : Prop := A = Cn (A ∩ {φ | InL V φ})

/-- A partition of `𝒜`. -/
def IsPartition (𝒜 : Set (Set (Fml P))) {n : ℕ} (σ : Fin n → Fml P) : Prop :=
  (∀ i, σ i ∈ events 𝒜) ∧ bigDisj Finset.univ σ ∈ ctx 𝒜 ∧ ∀ i j, i ≠ j → ∼(σ i ⋏ σ j) ∈ ctx 𝒜

section Axioms
-- The primitive: `pref 𝒜 A B` is `A ≿_𝒜 B`.
variable (pref : Set (Set (Fml P)) → Set (Fml P) → Set (Fml P) → Prop)

/-- `A ≻_𝒜 B`. -/
def Strict (𝒜 : Set (Set (Fml P))) (A B : Set (Fml P)) : Prop := pref 𝒜 A B ∧ ¬ pref 𝒜 B A

/-- `A ∼_𝒜 B`. -/
def Indiff (𝒜 : Set (Set (Fml P))) (A B : Set (Fml P)) : Prop := pref 𝒜 A B ∧ pref 𝒜 B A

/-- `σ` is null in `𝒜`. -/
def IsNull (𝒜 : Set (Set (Fml P))) (σ : Fml P) : Prop :=
  ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ D ∈ 𝒜, Indiff pref 𝒜 (A ◃σ▹ D) (B ◃σ▹ D)

/-- `𝒜` is non-trivial. -/
def NonTrivial (𝒜 : Set (Set (Fml P))) : Prop := ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, Strict pref 𝒜 A B

/-- Axioms P1–P8. -/
structure SEUAxioms : Prop where
  /-- P1 Order. -/
  order : ∀ 𝒜 [InD 𝒜], (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, pref 𝒜 A B ∨ pref 𝒜 B A) ∧
    ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ D ∈ 𝒜, pref 𝒜 A B → pref 𝒜 B D → pref 𝒜 A D
  /-- P2 Updating. -/
  update : ∀ 𝒜 [InD 𝒜], ∀ σ ∈ events 𝒜, ∼σ ∉ ctx 𝒜 → ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ D ∈ 𝒜,
    (pref (learn 𝒜 σ) (A + σ) (B + σ) ↔ pref 𝒜 (A ◃σ▹ D) (B ◃σ▹ D))
  /-- P3 Monotonicity. -/
  mono : ∀ 𝒜 [InD 𝒜], ∀ σ ∈ events 𝒜, ¬ IsNull pref 𝒜 σ → ∀ x y : Outcome 𝒜, ∀ A ∈ 𝒜,
    (pref 𝒜 (cst 𝒜 x ◃σ▹ A) (cst 𝒜 y ◃σ▹ A) ↔ pref 𝒜 (cst 𝒜 x) (cst 𝒜 y))
  /-- P4 Likelihood. -/
  lik : ∀ 𝒜 [InD 𝒜], ∀ σ ∈ events 𝒜, ∀ ρ ∈ events 𝒜, ∀ x y x' y' : Outcome 𝒜,
    Strict pref 𝒜 (cst 𝒜 x) (cst 𝒜 y) → Strict pref 𝒜 (cst 𝒜 x') (cst 𝒜 y') →
    (pref 𝒜 (cst 𝒜 x ◃σ▹ cst 𝒜 y) (cst 𝒜 x ◃ρ▹ cst 𝒜 y) ↔
      pref 𝒜 (cst 𝒜 x' ◃σ▹ cst 𝒜 y') (cst 𝒜 x' ◃ρ▹ cst 𝒜 y'))
  /-- P5 Nontriviality. -/
  nontriv : ∀ F : Set P, F.Finite → ∃ 𝒜, ∃ _ : InD 𝒜, NonTrivial pref 𝒜 ∧ Disjoint (outVars 𝒜) F
  /-- P6 Fineness. -/
  fine : ∀ 𝒜 [InD 𝒜], ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, Strict pref 𝒜 A B → ∀ x : Outcome 𝒜,
    ∃ (n : ℕ) (σ : Fin n → Fml P), IsPartition 𝒜 σ ∧
      ∀ i, Strict pref 𝒜 (cst 𝒜 x ◃σ i▹ A) B ∧ Strict pref 𝒜 A (cst 𝒜 x ◃σ i▹ B)
  /-- P7 Separability. -/
  sep : ∀ 𝒜 ℬ 𝒞 [InD 𝒜] [InD ℬ] [InD 𝒞], ctx ℬ = ctx 𝒜 → ctx 𝒞 = ctx 𝒜 →
    Disjoint (outVars 𝒜) (outVars ℬ) → outVars 𝒞 = outVars 𝒜 ∪ outVars ℬ →
    ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ D ∈ ℬ, AxIn (outVars ℬ)ᶜ A → AxIn (outVars ℬ)ᶜ B →
      AxIn (outVars 𝒜)ᶜ D → (pref 𝒜 A B ↔ pref 𝒞 (A + D) (B + D))
  /-- P8 Full support. -/
  full : ∀ 𝒜 [InD 𝒜], NonTrivial pref 𝒜 → ∀ σ ∈ events 𝒜, ∼σ ∉ ctx 𝒜 → ¬ IsNull pref 𝒜 σ

/-- `(u, μ)` represents every `≿_𝒜`, `𝒜 ∈ 𝔇`, by subjective expected utility. -/
def SEURep (u : P → ℝ) (μ : Fml P → ℝ) : Prop :=
  ∀ 𝒜 [InD 𝒜], ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, (pref 𝒜 A B ↔ SEU 𝒜 u μ B ≤ SEU 𝒜 u μ A)

end Axioms


/-! ## §4 Subjective expected utility: tools -/

/-! ### Sub-languages `L(V)` -/

/-- The (finitely many) variables of a formula. -/
def vars : Fml P → Finset P
  | var p => {p}
  | top => ∅
  | neg φ => vars φ
  | conj φ ψ => vars φ ∪ vars ψ

section InL
variable {V V' : Set P} {φ ψ : Fml P} {w w' : World P}

@[simp] theorem inL_var {p : P} : InL V (var p) ↔ p ∈ V := Iff.rfl
@[simp] theorem inL_top : InL V (⊤ : Fml P) := trivial
@[simp] theorem inL_top' : InL V (top : Fml P) := trivial
@[simp] theorem inL_bot : InL V (⊥ : Fml P) := trivial
@[simp] theorem inL_neg : InL V (∼φ) ↔ InL V φ := Iff.rfl
@[simp] theorem inL_conj : InL V (φ ⋏ ψ) ↔ InL V φ ∧ InL V ψ := Iff.rfl
@[simp] theorem inL_disj : InL V (φ ⋎ ψ) ↔ InL V φ ∧ InL V ψ := Iff.rfl
@[simp] theorem inL_imp : InL V (φ ⇒ ψ) ↔ InL V φ ∧ InL V ψ := Iff.rfl
@[simp] theorem inL_iff : InL V (φ ⇔ ψ) ↔ InL V φ ∧ InL V ψ := by
  simp only [Fml.iff, inL_conj, inL_imp]; tauto

theorem InL.mono (h : V ⊆ V') (hφ : InL V φ) : InL V' φ := by
  induction φ with
  | var p => exact h hφ
  | top => trivial
  | neg φ ih => exact ih hφ
  | conj φ ψ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩

theorem inL_iff_vars : InL V φ ↔ (vars φ : Set P) ⊆ V := by
  induction φ with
  | var p => simp [vars]
  | top => simp [vars]
  | neg φ ih => exact ih
  | conj φ ψ ih₁ ih₂ => simp only [inL_conj, vars, Finset.coe_union, union_subset_iff, ih₁, ih₂]

theorem inL_vars (φ : Fml P) : InL (vars φ : Set P) φ := inL_iff_vars.2 subset_rfl

theorem inL_bigConj {ι : Type*} {s : Finset ι} {f : ι → Fml P} (h : ∀ i ∈ s, InL V (f i)) :
    InL V (bigConj s f) :=
  bigConj_mem (S := {φ | InL V φ}) trivial (fun h₁ h₂ => ⟨h₁, h₂⟩) h

theorem inL_bigDisj {ι : Type*} {s : Finset ι} {f : ι → Fml P} (h : ∀ i ∈ s, InL V (f i)) :
    InL V (bigDisj s f) :=
  inL_bigConj (V := V) fun i hi => (h i hi : InL V (∼(f i)))

/-- Truth of `φ ∈ L(V)` depends only on the values of the variables in `V`. -/
theorem sat_congr_of_inL (hφ : InL V φ) (h : ∀ p ∈ V, w p = w' p) : Sat w φ ↔ Sat w' φ := by
  induction φ with
  | var p => simp [h p hφ]
  | top => exact Iff.rfl
  | neg φ ih => exact not_congr (ih hφ)
  | conj φ ψ ih₁ ih₂ => exact and_congr (ih₁ hφ.1) (ih₂ hφ.2)

end InL

/-! ### Updating a world on a set of variables, and substitution -/

/-- `upd w V y` agrees with `y` on `V` and with `w` off `V`. -/
def upd (w : World P) (V : Set P) (y : World P) : World P := fun p => if p ∈ V then y p else w p

section upd
variable {V W : Set P} {φ : Fml P} {w y : World P}

theorem sat_upd_of_compl (h : InL Vᶜ φ) : Sat (upd w V y) φ ↔ Sat w φ :=
  sat_congr_of_inL h fun p hp => by simp only [upd, ite_eq_right (show p ∉ V from hp)]

theorem sat_upd_of_inL (h : InL V φ) : Sat (upd w V y) φ ↔ Sat y φ :=
  sat_congr_of_inL h fun p hp => by simp only [upd, ite_eq_left hp]

@[simp] theorem upd_self : upd w V w = w := funext fun p => by unfold upd; split_ifs <;> rfl

theorem upd_apply_of_mem {p : P} (hp : p ∈ V) : upd w V y p = y p := ite_eq_left hp
theorem upd_apply_of_not_mem {p : P} (hp : p ∉ V) : upd w V y p = w p := ite_eq_right hp

/-- `φ[y/V]`: each `p ∈ V` replaced by `⊤` or `⊥` according to `y p`. -/
def substV (V : Set P) (y : World P) : Fml P → Fml P
  | var p => if p ∈ V then (if y p then ⊤ else ⊥) else var p
  | top => ⊤
  | neg φ => ∼(substV V y φ)
  | conj φ ψ => substV V y φ ⋏ substV V y ψ

theorem sat_substV : Sat w (substV V y φ) ↔ Sat (upd w V y) φ := by
  induction φ with
  | var p =>
    by_cases hp : p ∈ V
    · cases h : y p <;> simp [substV, hp, upd, h]
    · simp [substV, hp, upd]
  | top => exact Iff.rfl
  | neg φ ih => exact not_congr ih
  | conj φ ψ ih₁ ih₂ => exact and_congr ih₁ ih₂

theorem inL_substV (h : InL W φ) : InL (W \ V) (substV V y φ) := by
  induction φ with
  | var p =>
    by_cases hp : p ∈ V
    · simp only [substV, hp, ite_true]; split_ifs <;> simp
    · simp only [substV, hp, ite_false, inL_var]; exact ⟨h, hp⟩
  | top => trivial
  | neg φ ih => exact ih h
  | conj φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- Replace each variable `p` by the formula `s p`. -/
def substF (s : P → Fml P) : Fml P → Fml P
  | var p => s p
  | top => ⊤
  | neg φ => ∼(substF s φ)
  | conj φ ψ => substF s φ ⋏ substF s ψ

theorem sat_substF {s : P → Fml P} : Sat w (substF s φ) ↔ Sat (fun p => decide (Sat w (s p))) φ := by
  induction φ with
  | var p => simp [substF]
  | top => exact Iff.rfl
  | neg φ ih => exact not_congr ih
  | conj φ ψ ih₁ ih₂ => exact and_congr ih₁ ih₂

theorem inL_substF {s : P → Fml P} (h : ∀ p, InL W (s p)) : InL W (substF s φ) := by
  induction φ with
  | var p => exact h p
  | top => trivial
  | neg φ ih => exact ih
  | conj φ ψ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

end upd

/-! ### Canonical actions `⟨κ, σ⟩` and canonical problems `𝒜(κ, Q)` -/

/-- `⟨κ, σ⟩ := Cn({κ} ∪ {q ↔ σ_q : q ∈ Q})`. -/
def gen (κ : Fml P) (Q : Finset P) (σ : P → Fml P) : Set (Fml P) :=
  Cn (insert κ ((fun q => var q ⇔ σ q) '' (Q : Set P)))

/-- `σ ∈ L(V)^Q`. -/
def Adm (V : Set P) (Q : Finset P) (σ : P → Fml P) : Prop := ∀ q ∈ Q, InL V (σ q)

/-- The canonical problem `𝒜(κ, Q) := {⟨κ, σ⟩ : σ ∈ L(P \ Q)^Q}`. -/
def canon (κ : Fml P) (Q : Finset P) : Set (Set (Fml P)) :=
  {A | ∃ σ, Adm (↑Q)ᶜ Q σ ∧ A = gen κ Q σ}

/-- `σ_q := ⊤` for `q ∈ T` and `⊥` otherwise: `⟨κ, cstF T⟩` brings about the outcome `T`. -/
def cstF (T : Finset P) : P → Fml P := fun q => if q ∈ T then ⊤ else ⊥

/-- The formulas of a conditional action: `σ` on `ψ`, `ρ` off `ψ`. -/
def mixF (ψ : Fml P) (σ ρ : P → Fml P) : P → Fml P := fun q => (ψ ⋏ σ q) ⋎ (∼ψ ⋏ ρ q)

/-- `σ` on `Q`, `ρ` elsewhere. -/
def merge (Q : Finset P) (σ ρ : P → Fml P) : P → Fml P := fun p => if p ∈ Q then σ p else ρ p

/-- `τ_T[σ]`: the event on which `⟨κ, σ⟩` makes exactly the variables of `T` (among `Q`) true. -/
def evt (Q : Finset P) (σ : P → Fml P) (T : Finset P) : Fml P :=
  bigConj Q fun q => if q ∈ T then σ q else ∼(σ q)

section gen
variable {κ κ' ψ φ : Fml P} {Q R T T' : Finset P} {σ ρ : P → Fml P} {V : Set P} {w : World P}

theorem isAction_gen : IsAction (gen κ Q σ) := isAction_Cn _

@[simp] theorem mem_Mods_gen :
    w ∈ Mods (gen κ Q σ) ↔ Sat w κ ∧ ∀ q ∈ Q, (w q = true ↔ Sat w (σ q)) := by
  simp [gen, Mods_Cn, mem_Mods]

theorem mem_gen : φ ∈ gen κ Q σ ↔ ∀ w, Sat w κ → (∀ q ∈ Q, (w q = true ↔ Sat w (σ q))) → Sat w φ := by
  rw [isAction_gen.mem_iff]; simp

@[simp] theorem sat_cstF {q : P} : Sat w (cstF T q) ↔ q ∈ T := by
  unfold cstF; split_ifs <;> simp_all

@[simp] theorem inL_cstF {q : P} : InL V (cstF T q) := by unfold cstF; split_ifs <;> simp

theorem adm_cstF : Adm V Q (cstF T) := fun _ _ => inL_cstF

@[simp] theorem sat_mixF {q : P} : Sat w (mixF ψ σ ρ q) ↔ (Sat w ψ ∧ Sat w (σ q)) ∨ (¬ Sat w ψ ∧ Sat w (ρ q)) := by
  simp [mixF]

theorem adm_mixF (hψ : InL V ψ) (hσ : Adm V Q σ) (hρ : Adm V Q ρ) : Adm V Q (mixF ψ σ ρ) :=
  fun q hq => by simp [mixF, hψ, hσ q hq, hρ q hq]

@[simp] theorem sat_evt : Sat w (evt Q σ T) ↔ ∀ q ∈ Q, (Sat w (σ q) ↔ q ∈ T) := by
  simp only [evt, sat_bigConj]
  refine forall₂_congr fun q _ => ?_
  split_ifs with h <;> simp [h]

theorem inL_evt (hσ : Adm V Q σ) : InL V (evt Q σ T) :=
  inL_bigConj fun q hq => by split_ifs <;> simp [hσ q hq]

theorem gen_congr (h : ∀ w, Sat w κ → ∀ q ∈ Q, (Sat w (σ q) ↔ Sat w (ρ q))) :
    gen κ Q σ = gen κ Q ρ :=
  isAction_gen.ext' isAction_gen <| ext fun w => by
    simp only [mem_Mods_gen]
    exact ⟨fun ⟨hk, hq⟩ => ⟨hk, fun q hqQ => (hq q hqQ).trans (h w hk q hqQ)⟩,
      fun ⟨hk, hq⟩ => ⟨hk, fun q hqQ => (hq q hqQ).trans (h w hk q hqQ).symm⟩⟩

theorem gen_congr_kappa (h : ∀ w, Sat w κ ↔ Sat w κ') : gen κ Q σ = gen κ' Q σ :=
  isAction_gen.ext' isAction_gen <| ext fun w => by simp only [mem_Mods_gen, h]

/-- The model of `⟨κ, σ⟩` above `v`. -/
def gpt (Q : Finset P) (σ : P → Fml P) (v : World P) : World P :=
  upd v (Q : Set P) fun p => decide (Sat v (σ p))

theorem sat_gpt_of_compl (h : InL (↑Q)ᶜ φ) : Sat (gpt Q σ w) φ ↔ Sat w φ := sat_upd_of_compl h

theorem gpt_mem (hσ : Adm (↑Q)ᶜ Q σ) (hκ : InL (↑Q)ᶜ κ) (hw : Sat w κ) : gpt Q σ w ∈ Mods (gen κ Q σ) := by
  refine mem_Mods_gen.2 ⟨(sat_gpt_of_compl hκ).2 hw, fun q hq => ?_⟩
  rw [sat_gpt_of_compl (hσ q hq), gpt, upd_apply_of_mem (Finset.mem_coe.2 hq), decide_eq_true_iff]

/-- `⟨κ, σ⟩ ◃ψ▹ ⟨κ, ρ⟩ = ⟨κ, σ ◃ψ▹ ρ⟩`. -/
theorem cond_gen : gen κ Q σ ◃ψ▹ gen κ Q ρ = gen κ Q (mixF ψ σ ρ) :=
  isAction_cond.ext' isAction_gen <| ext fun w => by
    simp only [Mods_cond, mem_union, mem_inter_iff, mem_Mods_gen, mem_ofPred_eq, sat_mixF]
    by_cases hψ : Sat w ψ <;> simp [hψ]

theorem gen_plus (h : ∀ w, Sat w κ → (Sat w ψ ↔ Sat w φ)) : gen κ Q σ + ψ = gen (κ ⋏ φ) Q σ :=
  (isAction_plus_fml _ _).ext' isAction_gen <| ext fun w => by
    simp only [Mods_plus_fml, mem_inter_iff, mem_Mods_gen, mem_ofPred_eq, sat_conj]
    constructor
    · rintro ⟨⟨hk, hq⟩, hψ⟩; exact ⟨⟨hk, (h w hk).1 hψ⟩, hq⟩
    · rintro ⟨⟨hk, hφ⟩, hq⟩; exact ⟨⟨hk, hq⟩, (h w hk).2 hφ⟩

theorem gen_add_gen (hQR : Disjoint Q R) :
    gen κ Q σ + gen κ R ρ = gen κ (Q ∪ R) (merge Q σ ρ) :=
  (isAction_plus _ _).ext' isAction_gen <| ext fun w => by
    simp only [Mods_plus, mem_inter_iff, mem_Mods_gen, Finset.mem_union]
    constructor
    · rintro ⟨⟨hk, hq⟩, -, hr⟩
      refine ⟨hk, fun p hp => ?_⟩
      by_cases hpQ : p ∈ Q
      · simp only [merge, hpQ, ite_true]; exact hq p hpQ
      · simp only [merge, hpQ, ite_false]; exact hr p (hp.resolve_left hpQ)
    · rintro ⟨hk, hp⟩
      refine ⟨⟨hk, fun q hq => by simpa [merge, hq] using hp q (.inl hq)⟩, hk, fun r hr => ?_⟩
      have : r ∉ Q := fun h => Finset.disjoint_left.1 hQR h hr
      simpa [merge, this] using hp r (.inr hr)

end gen


/-! ### Lemma `canon` (a) -/

/-- Standing hypotheses on `𝒜(κ, Q)`: `Q` is non-empty and `κ ∈ L(P \ Q)` is consistent. -/
structure Good (κ : Fml P) (Q : Finset P) : Prop where
  ne : Q.Nonempty
  inL : InL (↑Q)ᶜ κ
  cons : ∃ w, Sat w κ

section canonA
variable {κ φ ψ : Fml P} {Q : Finset P} {σ ρ π : P → Fml P} {w : World P} {V : Set P}

theorem inL_univ : InL univ φ := by
  induction φ with
  | var p => trivial
  | top => trivial
  | neg φ ih => exact ih
  | conj φ ψ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

theorem inL_substV_compl {y : World P} : InL Vᶜ (substV V y φ) := by
  simpa [compl_eq_univ_sdiff] using inL_substV (V := V) (y := y) (inL_univ (φ := φ))

theorem gen_mem_canon (hσ : Adm (↑Q)ᶜ Q σ) : gen κ Q σ ∈ canon κ Q := ⟨σ, hσ, rfl⟩

theorem sat_cstF_filter {y : World P} {q : P} (hq : q ∈ Q) :
    Sat w (cstF (Q.filter fun p => y p = true) q) ↔ y q = true := by simp [hq]

theorem ctx_canon : ctx (canon κ Q) = Cn {κ} := by
  ext φ
  simp only [ctx, mem_sInter, mem_Cn, Mods_singleton, mem_ofPred_eq]
  constructor
  · intro hφ w hw
    exact mem_gen.1 (hφ _ (gen_mem_canon (σ := cstF (Q.filter fun p => w p = true)) adm_cstF)) w hw
      fun q hq => (sat_cstF_filter hq).symm
  · rintro hφ _ ⟨σ, -, rfl⟩
    exact mem_gen.2 fun w hk _ => hφ w hk

theorem inL_mem_events (hψ : InL (↑Q)ᶜ ψ) : ψ ∈ events (canon κ Q) := by
  rintro _ ⟨σ, hσ, rfl⟩ _ ⟨ρ, hρ, rfl⟩
  rw [cond_gen]; exact gen_mem_canon (adm_mixF hψ hσ hρ)

theorem upd_off {z : World P} {p : P} (hp : p ∉ Q) : upd w (↑Q) z p = w p :=
  upd_apply_of_not_mem (by simpa using hp)

theorem upd_on {z : World P} {p : P} (hp : p ∈ Q) : upd w (↑Q) z p = z p :=
  upd_apply_of_mem (Finset.mem_coe.2 hp)

/-- A model of `⟨κ, π⟩` is determined by its values off `Q`. -/
theorem eq_gpt (hπ : Adm (↑Q)ᶜ Q π) {w' : World P} (hw' : w' ∈ Mods (gen κ Q π))
    (hoff : ∀ p ∉ Q, w' p = w p) : w' = gpt Q π w := by
  funext p
  by_cases hp : p ∈ Q
  · rw [gpt, upd_on hp]
    have h1 := (mem_Mods_gen.1 hw').2 p hp
    have h2 : Sat w' (π p) ↔ Sat w (π p) := sat_congr_of_inL (hπ p hp) fun r hr => hoff r hr
    exact Bool.eq_iff_iff.2 (by rw [h1, h2, decide_eq_true_iff])
  · rw [gpt, upd_off hp]; exact hoff p hp

theorem eq_upd_of_mem_cst {y w' : World P}
    (hw' : w' ∈ Mods (gen κ Q (cstF (Q.filter fun p => y p = true))))
    (hoff : ∀ p ∉ Q, w' p = w p) : w' = upd w Q y := by
  funext p
  by_cases hp : p ∈ Q
  · rw [upd_on hp]
    have := (mem_Mods_gen.1 hw').2 p hp
    rw [sat_cstF_filter hp] at this
    exact Bool.eq_iff_iff.2 this
  · rw [upd_off hp]; exact hoff p hp

theorem upd_mem_cst {y : World P} (hκ : InL (↑Q)ᶜ κ) (hw : Sat w κ) :
    upd w Q y ∈ Mods (gen κ Q (cstF (Q.filter fun p => y p = true))) :=
  mem_Mods_gen.2 ⟨(sat_upd_of_compl hκ).2 hw, fun q hq => by rw [sat_cstF_filter hq, upd_on hq]⟩

/-- The truth of an event of `𝒜(κ, Q)` at a model of `κ` does not depend on the values of the
variables in `Q`. -/
theorem events_indep (hκ : InL (↑Q)ᶜ κ) (hφ : φ ∈ events (canon κ Q)) (hw : Sat w κ)
    (y y' : World P) : Sat (upd w Q y) φ ↔ Sat (upd w Q y') φ := by
  by_cases hyy : ∀ q ∈ Q, y q = y' q
  · have : upd w Q y = upd w Q y' := funext fun p => by
      by_cases hp : p ∈ Q
      · rw [upd_on hp, upd_on hp, hyy p hp]
      · rw [upd_off hp, upd_off hp]
    rw [this]
  push Not at hyy
  obtain ⟨q₀, hq₀, hne⟩ := hyy
  obtain ⟨π, hπ, hAB⟩ := hφ _ (gen_mem_canon (κ := κ) (σ := cstF (Q.filter fun p => y p = true)) adm_cstF)
    _ (gen_mem_canon (κ := κ) (σ := cstF (Q.filter fun p => y' p = true)) adm_cstF)
  have hM := congrArg Mods hAB
  rw [Mods_cond] at hM
  have h₁A := upd_mem_cst (y := y) hκ hw
  have h₂B := upd_mem_cst (y := y') hκ hw
  have hoff : ∀ z : World P, ∀ p ∉ Q, upd w Q z p = w p := fun z p hp => upd_off hp
  have hne' : upd w Q y ≠ upd w Q y' := fun he => hne <| by
    have := congrFun he q₀; rwa [upd_on hq₀, upd_on hq₀] at this
  have h₁B : upd w Q y ∉ Mods (gen κ Q (cstF (Q.filter fun p => y' p = true))) :=
    fun hB => hne' (eq_upd_of_mem_cst hB (hoff y))
  have h₂A : upd w Q y' ∉ Mods (gen κ Q (cstF (Q.filter fun p => y p = true))) :=
    fun hA => hne' (eq_upd_of_mem_cst hA (hoff y')).symm
  have m₁ : upd w Q y ∈ Mods (gen κ Q π) ↔ Sat (upd w Q y) φ := by
    rw [← hM]; simp [h₁A, h₁B]
  have m₂ : upd w Q y' ∈ Mods (gen κ Q π) ↔ ¬ Sat (upd w Q y') φ := by
    rw [← hM]; simp [h₂A, h₂B]
  have hgM : gpt Q π w ∈ Mods (gen κ Q π) := gpt_mem hπ hκ hw
  have hgoff : ∀ p ∉ Q, gpt Q π w p = w p := fun p hp => upd_off hp
  have uniq : ∀ z, upd w Q z ∈ Mods (gen κ Q π) → upd w Q z = gpt Q π w :=
    fun z hz => eq_gpt hπ hz (hoff z)
  have hg := hgM
  rw [← hM] at hg
  rcases hg with ⟨hgA, -⟩ | ⟨hgB, -⟩
  · have i₁ : upd w Q y ∈ Mods (gen κ Q π) := eq_upd_of_mem_cst hgA hgoff ▸ hgM
    have n₂ : upd w Q y' ∉ Mods (gen κ Q π) := fun h₂ => hne' ((uniq y i₁).trans (uniq y' h₂).symm)
    exact ⟨fun _ => not_not.1 (mt m₂.2 n₂), fun _ => m₁.1 i₁⟩
  · have i₂ : upd w Q y' ∈ Mods (gen κ Q π) := eq_upd_of_mem_cst hgB hgoff ▸ hgM
    have n₁ : upd w Q y ∉ Mods (gen κ Q π) := fun h₁ => hne' ((uniq y h₁).trans (uniq y' i₂).symm)
    exact ⟨fun h₁ => absurd (m₁.2 h₁) n₁, fun h₂ => absurd h₂ (m₂.1 i₂)⟩

/-- Every event of `𝒜(κ, Q)` is `≡`-equivalent to a formula of `L(P \ Q)`. -/
theorem sat_substV_of_events (hκ : InL (↑Q)ᶜ κ) (hφ : φ ∈ events (canon κ Q)) (hw : Sat w κ)
    (y : World P) : Sat w (substV Q y φ) ↔ Sat w φ := by
  rw [sat_substV, events_indep hκ hφ hw y w, upd_self]

theorem outVars_canon (h : Good κ Q) : outVars (canon κ Q) = ↑Q := by
  ext p
  simp only [outVars, mem_ofPred_eq, Finset.mem_coe]
  constructor
  · intro hp; by_contra hpQ; exact hp (inL_mem_events (show InL (↑Q)ᶜ (var p) from hpQ))
  · intro hpQ hev
    obtain ⟨w, hw⟩ := h.cons
    have := events_indep h.inL hev hw (fun _ => true) (fun _ => false)
    simp [upd_on hpQ] at this

theorem exo_canon (h : Good κ Q) : Exo (canon κ Q) := by
  rintro _ ⟨π, hπ, rfl⟩ σ hσ hσA
  rw [ctx_canon]
  refine mem_Cn.2 fun w hw => ?_
  have hw : Sat w κ := by simpa using hw
  have := isAction_gen.mem_iff.1 hσA _ (gpt_mem hπ h.inL hw)
  rwa [gpt, events_indep h.inL hσ hw _ w, upd_self] at this

theorem det_canon : Det (canon κ Q) := by
  rintro _ ⟨π, hπ, rfl⟩ φ
  let s : P → Fml P := fun p => if p ∈ Q then π p else var p
  refine ⟨substF s φ, inL_mem_events (inL_substF fun p => ?_), mem_gen.2 fun w _ hq => ?_⟩
  · by_cases hp : p ∈ Q
    · simp only [s, hp, ite_true]; exact hπ p hp
    · simp only [s, hp, ite_false]; exact hp
  · have : (fun p => decide (Sat w (s p))) = w := funext fun p => by
      by_cases hp : p ∈ Q
      · simp only [s, hp, ite_true]; exact Bool.eq_iff_iff.2 (by simpa using (hq p hp).symm)
      · simp [s, hp]
    rw [sat_iff, sat_substF, this]

theorem canon_dp (h : Good κ Q) : DecisionProblem (canon κ Q) where
  nonempty := ⟨_, gen_mem_canon (σ := cstF ∅) adm_cstF⟩
  isAction := by rintro _ ⟨σ, -, rfl⟩; exact isAction_gen
  consistent := by
    rintro _ ⟨σ, hσ, rfl⟩ hbot
    obtain ⟨w, hw⟩ := h.cons
    exact sat_bot (isAction_gen.mem_iff.1 hbot _ (gpt_mem hσ h.inL hw))

theorem ctl_canon (h : Good κ Q) : Ctl (canon κ Q) := by
  have := canon_dp h
  intro x
  have hO := outVars_canon h
  let T : Finset P := Q.filter fun p => ∃ hp : p ∈ outVars (canon κ Q), x ⟨p, hp⟩ = true
  refine ⟨gen κ Q (cstF T), gen_mem_canon adm_cstF, fun q => mem_gen.2 fun w _ hq => ?_⟩
  have hqQ : q.1 ∈ Q := (Set.ext_iff.1 hO q.1).1 q.2
  rw [sat_lit]
  have := hq q.1 hqQ
  rw [sat_cstF] at this
  simp only [T, Finset.mem_filter, hqQ, true_and] at this
  refine Bool.eq_iff_iff.2 (this.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨q.2, h⟩⟩)

/-- Lemma `canon` (a): `𝒜(κ, Q) ∈ 𝔇`. -/
theorem canon_InD (h : Good κ Q) : InD (canon κ Q) :=
  { canon_dp h with
    fin := by rw [outVars_canon h]; exact Q.finite_toSet
    ne := by rw [outVars_canon h]; exact h.ne
    finAx := ⟨κ, ctx_canon⟩
    exo := exo_canon h
    det := det_canon
    ctl := ctl_canon h }

end canonA


/-! ### Lemma `canon` (b)–(d) -/

section misc
variable {κ κ' φ ψ : Fml P} {Q R : Finset P} {σ ρ : P → Fml P} {w : World P} {Γ Δ : Set (Fml P)}

theorem Cn_mono (h : Γ ⊆ Δ) : Cn Γ ⊆ Cn Δ := fun _ hφ w hw => hφ w fun γ hγ => hw γ (h hγ)

theorem canon_congr_kappa (h : ∀ w, Sat w κ ↔ Sat w κ') : canon κ Q = canon κ' Q := by
  ext A; simp only [canon, mem_ofPred_eq, gen_congr_kappa h]

/-- If every model of `⟨κ, σ⟩`... : the world obtained by substituting `σ` on `Q` is `w` itself. -/
theorem substF_world (hq : ∀ q ∈ Q, (w q = true ↔ Sat w (σ q))) :
    (fun p => decide (Sat w (if p ∈ Q then σ p else var p))) = w := funext fun p => by
  by_cases hp : p ∈ Q
  · simp only [hp, ite_true]; exact Bool.eq_iff_iff.2 (by simpa using (hq p hp).symm)
  · simp [hp]

theorem sat_substF_Q (hq : ∀ q ∈ Q, (w q = true ↔ Sat w (σ q))) :
    Sat w (substF (fun p => if p ∈ Q then σ p else var p) φ) ↔ Sat w φ := by
  rw [sat_substF, substF_world hq]

theorem inL_substF_Q {V : Set P} (hσ : ∀ q ∈ Q, InL V (σ q)) (hV : ∀ p ∉ Q, p ∈ V) :
    InL V (substF (fun p => if p ∈ Q then σ p else var p) φ) :=
  inL_substF fun p => by
    by_cases hp : p ∈ Q
    · simp only [hp, ite_true]; exact hσ p hp
    · simp only [hp, ite_false]; exact hV p hp

end misc

section canonB
variable {𝒜 : Set (Set (Fml P))} [InD 𝒜] {φ σ : Fml P}

theorem inL_subst (x : Outcome 𝒜) : InL (outVars 𝒜)ᶜ (subst x φ) := by
  induction φ with
  | var p =>
    unfold subst; split_ifs with h h'
    · exact inL_top
    · exact inL_bot
    · exact h
  | top => trivial
  | neg φ ih => exact ih
  | conj φ ψ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

theorem inL_events (h : InL (outVars 𝒜)ᶜ φ) : φ ∈ events 𝒜 := by
  induction φ with
  | var p => exact not_not.1 h
  | top => exact top_mem_events
  | neg φ ih => exact events_isSubalgebra.neg_mem (ih h)
  | conj φ ψ ih₁ ih₂ => exact events_isSubalgebra.conj_mem (ih₁ h.1) (ih₂ h.2)

theorem iff_mem_events {φ ψ : Fml P} (h₁ : φ ∈ events 𝒜) (h₂ : ψ ∈ events 𝒜) : (φ ⇔ ψ) ∈ events 𝒜 :=
  have hs := (events_isSubalgebra (𝒜 := 𝒜))
  hs.conj_mem (hs.neg_mem (hs.conj_mem h₁ (hs.neg_mem h₂))) (hs.neg_mem (hs.conj_mem h₂ (hs.neg_mem h₁)))

theorem foldr_mem_events {l : List (Fml P)} (hl : ∀ φ ∈ l, φ ∈ events 𝒜) :
    l.foldr (· ⋏ ·) ⊤ ∈ events 𝒜 := by
  induction l with
  | nil => exact top_mem_events
  | cons φ l ih =>
    exact events_isSubalgebra.conj_mem (hl φ (by simp)) (ih fun ψ hψ => hl ψ (by simp [hψ]))

theorem State.foldr_mem_iff (ω : State 𝒜) {l : List (Fml P)} (hl : ∀ φ ∈ l, φ ∈ events 𝒜) :
    l.foldr (· ⋏ ·) ⊤ ∈ ω.1 ↔ ∀ φ ∈ l, φ ∈ ω.1 := by
  induction l with
  | nil => simp [ω.top_mem]
  | cons φ l ih =>
    have h₁ : ∀ ψ ∈ l, ψ ∈ events 𝒜 := fun ψ hψ => hl ψ (by simp [hψ])
    rw [List.foldr_cons, ω.conj_mem_iff (hl φ (by simp)) (foldr_mem_events h₁), ih h₁]
    simp

theorem State.bigConj_mem_iff (ω : State 𝒜) {ι : Type*} {s : Finset ι} {f : ι → Fml P}
    (hf : ∀ i ∈ s, f i ∈ events 𝒜) : bigConj s f ∈ ω.1 ↔ ∀ i ∈ s, f i ∈ ω.1 := by
  unfold bigConj
  rw [ω.foldr_mem_iff (by simpa using hf)]
  simp

theorem subst_mem_ctx (x : Outcome 𝒜) (hφ : φ ∈ ctx 𝒜) : subst x φ ∈ ctx 𝒜 := by
  have := (InD.fin (𝒜 := 𝒜)).fintype
  obtain ⟨hA, -⟩ := const_rep InD.exo InD.det InD.ctl x
  exact InD.exo _ hA _ (subst_mem x φ) (mem_plus_fml.2 fun w hw ht => (sat_subst ht φ).2 (hw _ hφ))

theorem sat_subst_of_events (hσ : σ ∈ events 𝒜) (x : Outcome 𝒜) {w : World P}
    (hw : w ∈ Mods (ctx 𝒜)) : Sat w (subst x σ) ↔ Sat w σ := by
  have := (InD.fin (𝒜 := 𝒜)).fintype
  obtain ⟨hA, -⟩ := const_rep InD.exo InD.det InD.ctl x
  have : (σ ⇔ subst x σ) ∈ ctx 𝒜 := InD.exo _ hA _ (iff_mem_events hσ (subst_mem x σ))
    (mem_plus_fml.2 fun v _ ht => sat_iff.2 (sat_subst ht σ).symm)
  exact (sat_iff.1 (hw _ this)).symm

/-- Under A1, an action of `𝒜` containing `q ↔ σ_q` (`σ_q ∈ L(P \ Q)`) for all `q ∈ Q = O(𝒜)` is
`⟨κ, σ⟩`. -/
theorem eq_gen_of {κ : Fml P} {Q : Finset P} (hQ : (↑Q : Set P) = outVars 𝒜) (hctx : ctx 𝒜 = Cn {κ})
    {A : Set (Fml P)} (hA : A ∈ 𝒜) {s : P → Fml P} (hs : Adm (↑Q)ᶜ Q s)
    (hsA : ∀ q ∈ Q, (var q ⇔ s q) ∈ A) : A = gen κ Q s := by
  have hAa := isAction_of_mem hA
  have hκ : κ ∈ ctx 𝒜 := by rw [hctx]; exact subset_Cn (mem_singleton κ)
  have hmods : ∀ v ∈ Mods A, ∀ q ∈ Q, (v q = true ↔ Sat v (s q)) := fun v hv q hq => by
    simpa using hv _ (hsA q hq)
  have hsub : gen κ Q s ⊆ A := fun φ hφ =>
    hAa.mem_of fun v hv => mem_gen.1 hφ v (hv _ (ctx_subset hA hκ)) (hmods v hv)
  refine hAa.ext' isAction_gen (subset_antisymm (fun v hv γ hγ => hv γ (hsub hγ)) fun v hv α hα => ?_)
  obtain ⟨hvκ, hvq⟩ := mem_Mods_gen.1 hv
  set α' := substF (fun p => if p ∈ Q then s p else var p) α
  have hα'A : α' ∈ A := hAa.mem_of fun v' hv' => (sat_substF_Q (hmods v' hv')).2 (hv' _ hα)
  have hα'ev : α' ∈ events 𝒜 := inL_events (hQ ▸ inL_substF_Q hs fun p hp => hp)
  have hα'C : α' ∈ Cn {κ} := hctx ▸ InD.exo A hA α' hα'ev hα'A
  exact (sat_substF_Q hvq).1 (hα'C v (by simpa using hvκ))

variable [Fintype (outVars 𝒜)]

theorem var_mem_plus_iff {A : Set (Fml P)} (hA : A ∈ 𝒜) {f : Act 𝒜} (hf : Represents f A)
    (ω : State 𝒜) (q : outVars 𝒜) : var q.1 ∈ A + ω.1 ↔ f ω q = true := by
  have hτ := (hf ω).1
  have hcons := (complete_of_exo_det InD.exo InD.det hA ω).1
  have hlit : lit (f ω) q ∈ A + ω.1 :=
    (isAction_plus _ _).mem_of fun w hw => sat_lit.2 (sat_tau.1 (hw _ hτ) q)
  cases hfq : f ω q
  · simp only [lit, hfq] at hlit
    refine ⟨fun hv => absurd ((isAction_plus _ _).mem_of fun w hw => ?_) hcons, fun h => by cases h⟩
    exact (sat_neg.1 (hw _ hlit) (hw _ hv)).elim
  · simp only [lit, hfq, ite_true] at hlit; simp [hlit]

end canonB

/-- Lemma `canon` (b): every `𝒜 ∈ 𝔇` is `𝒜(κ, O(𝒜))` for some `κ ∈ L(S(𝒜))` with
`C_𝒜 = Cn(κ)`. -/
theorem exists_canon (𝒜 : Set (Set (Fml P))) [InD 𝒜] : ∃ (κ : Fml P) (Q : Finset P),
    (↑Q : Set P) = outVars 𝒜 ∧ Good κ Q ∧ ctx 𝒜 = Cn {κ} ∧ 𝒜 = canon κ Q := by
  have : Fintype (outVars 𝒜) := (InD.fin (𝒜 := 𝒜)).fintype
  set Q := (InD.fin (𝒜 := 𝒜)).toFinset with hQdef
  have hQ : (↑Q : Set P) = outVars 𝒜 := Set.Finite.coe_toFinset _
  have hQc : ∀ {φ : Fml P}, InL (outVars 𝒜)ᶜ φ → InL (↑Q)ᶜ φ := fun h => hQ ▸ h
  obtain ⟨κ₀, hκ₀⟩ := InD.finAx (𝒜 := 𝒜)
  set κ := bigConj Finset.univ fun x : Outcome 𝒜 => subst x κ₀
  have hκ₀C : κ₀ ∈ ctx 𝒜 := by rw [hκ₀]; exact subset_Cn (mem_singleton κ₀)
  have hκC : κ ∈ ctx 𝒜 := bigConj_mem top_mem_ctx
    (fun h₁ h₂ => isAction_ctx.mem_of fun w hw => ⟨hw _ h₁, hw _ h₂⟩) fun x _ => subst_mem_ctx x hκ₀C
  have hctx : ctx 𝒜 = Cn {κ} := isAction_ctx.ext' (isAction_Cn _) <| by
    rw [Mods_Cn, Mods_singleton]
    ext w
    refine ⟨fun hw => hw _ hκC, fun hw => ?_⟩
    rw [hκ₀, Mods_Cn, Mods_singleton]
    have hx : Sat w (tau (fun q : outVars 𝒜 => w q.1)) := sat_tau.2 fun q => rfl
    exact (sat_subst hx κ₀).1 (sat_bigConj.1 hw _ (Finset.mem_univ _))
  have hκL : InL (↑Q)ᶜ κ := hQc (inL_bigConj fun x _ => inL_subst x)
  have hcons : ∃ w, Sat w κ := by
    by_contra hn; push Not at hn
    obtain ⟨A, hA⟩ := DecisionProblem.nonempty (𝒜 := 𝒜)
    refine DecisionProblem.consistent A hA (ctx_subset hA ?_)
    rw [hctx]; exact mem_Cn.2 fun w hw => absurd (by simpa using hw) (hn w)
  have hne : Q.Nonempty := by
    obtain ⟨p, hp⟩ := InD.ne (𝒜 := 𝒜); exact ⟨p, by rw [← Finset.mem_coe, hQ]; exact hp⟩
  refine ⟨κ, Q, hQ, ⟨hne, hκL, hcons⟩, hctx, subset_antisymm ?_ ?_⟩
  · -- `𝒜 ⊆ 𝒜(κ, Q)`
    intro A hA
    choose s₀ hs₀ hs₀A using fun q : P => InD.det A hA (var q)
    let x₀ : Outcome 𝒜 := fun _ => false
    refine ⟨fun q => subst x₀ (s₀ q), fun q _ => hQc (inL_subst x₀), ?_⟩
    refine eq_gen_of hQ hctx hA (fun q _ => hQc (inL_subst x₀)) fun q _ => ?_
    exact (isAction_of_mem hA).mem_of fun w hw => by
      rw [sat_iff, sat_subst_of_events (hs₀ q) x₀ (Mods_subset_ctx hA hw)]
      exact sat_iff.1 (hw _ (hs₀A q))
  · -- `𝒜(κ, Q) ⊆ 𝒜`
    rintro _ ⟨s, hs, rfl⟩
    have hsE : ∀ q ∈ Q, s q ∈ events 𝒜 := fun q hq => inL_events (hQ ▸ hs q hq)
    have hsE' : ∀ q : outVars 𝒜, s q.1 ∈ events 𝒜 := fun q =>
      hsE q.1 (by rw [← Finset.mem_coe, hQ]; exact q.2)
    let f : Act 𝒜 := fun ω q => decide (s q.1 ∈ ω.1)
    have hfm : IsMeasurable f := fun x => by
      refine ⟨bigConj Finset.univ fun q : outVars 𝒜 => if x q then s q.1 else ∼(s q.1),
        bigConj_mem top_mem_events events_isSubalgebra.conj_mem fun q _ => ?_, ?_⟩
      · split_ifs; exacts [hsE' q, events_isSubalgebra.neg_mem (hsE' q)]
      · ext ω
        rw [mem_preimage, mem_singleton_iff, mem_ofPred_eq, ω.bigConj_mem_iff fun q _ => by
          split_ifs; exacts [hsE' q, events_isSubalgebra.neg_mem (hsE' q)]]
        simp only [Finset.mem_univ, true_implies, funext_iff, f]
        refine forall_congr' fun q => ?_
        cases hx : x q <;> simp [ω.neg_mem_iff (hsE' q)]
    obtain ⟨A, hA, hfA⟩ := rep_surj InD.exo InD.det InD.ctl hfm
    have : A = gen κ Q s := eq_gen_of hQ hctx hA hs fun q hq => by
      have hq' : q ∈ outVars 𝒜 := by rw [← hQ]; exact hq
      obtain ⟨σ', hσ', hσ'A⟩ := InD.det A hA (var q)
      have key : ∀ ω : State 𝒜, σ' ∈ ω.1 ↔ s q ∈ ω.1 := fun ω => by
        rw [eventmap_state InD.exo InD.det hA hσ' hσ'A ω, var_mem_plus_iff hA hfA ω ⟨q, hq'⟩]
        simp [f]
      have h₁ := (stone_subset hσ' (hsE q hq)).1 fun ω => (key ω).1
      have h₂ := (stone_subset (hsE q hq) hσ').1 fun ω => (key ω).2
      exact (isAction_of_mem hA).mem_of fun w hw => by
        have e₁ := sat_imp.1 (hw _ (ctx_subset hA h₁))
        have e₂ := sat_imp.1 (hw _ (ctx_subset hA h₂))
        have e₃ := sat_iff.1 (hw _ hσ'A)
        exact sat_iff.2 ⟨fun h => e₁ (e₃.1 h), fun h => e₃.2 (e₂ h)⟩
    exact this ▸ hA

section canonCD
variable {κ φ ψ σ' : Fml P} {Q R : Finset P} {σ ρ : P → Fml P}

/-- Lemma `canon` (c). -/
theorem learn_canon (_hψ : InL (↑Q)ᶜ ψ) (heq : ∀ w, Sat w κ → (Sat w σ' ↔ Sat w ψ)) :
    learn (canon κ Q) σ' = canon (κ ⋏ ψ) Q := by
  ext A; constructor
  · rintro ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩; exact ⟨ρ, hρ, gen_plus heq⟩
  · rintro ⟨ρ, hρ, rfl⟩; exact ⟨_, ⟨ρ, hρ, rfl⟩, gen_plus heq⟩

theorem compl_union_eq (Q R : Finset P) : (↑(Q ∪ R) : Set P)ᶜ = (↑Q)ᶜ \ ↑R := by
  ext p; simp

/-- Lemma `canon` (d), (←). -/
theorem axIn_gen (hQR : Disjoint Q R) (hκ : InL (↑R)ᶜ κ) (hσ : Adm (↑R)ᶜ Q σ) :
    AxIn (↑R)ᶜ (gen κ Q σ) := by
  have hΓ : insert κ ((fun q => var q ⇔ σ q) '' (Q : Set P)) ⊆ gen κ Q σ ∩ {φ | InL (↑R)ᶜ φ} := by
    rintro φ (rfl | ⟨q, hq, rfl⟩)
    · exact ⟨subset_Cn (mem_insert _ _), hκ⟩
    · refine ⟨subset_Cn (mem_insert_of_mem _ ⟨q, hq, rfl⟩), ?_⟩
      simp only [mem_ofPred_eq, inL_iff, inL_var]
      exact ⟨fun h => Finset.disjoint_left.1 hQR hq h, hσ q hq⟩
  refine subset_antisymm (Cn_mono hΓ) ?_
  calc Cn (gen κ Q σ ∩ {φ | InL (↑R)ᶜ φ}) ⊆ Cn (gen κ Q σ) := Cn_mono inter_subset_left
    _ = gen κ Q σ := isAction_gen

/-- Lemma `canon` (d), (→). -/
theorem gen_eq_of_axIn (hQR : Disjoint Q R) (hκ : InL (↑Q)ᶜ κ) (hσ : Adm (↑Q)ᶜ Q σ)
    (hax : AxIn (↑R)ᶜ (gen κ Q σ)) (y : World P) :
    Adm (↑(Q ∪ R))ᶜ Q (fun q => substV (↑R) y (σ q)) ∧
      gen κ Q σ = gen κ Q (fun q => substV (↑R) y (σ q)) := by
  have hadm : Adm (↑(Q ∪ R))ᶜ Q (fun q => substV (↑R) y (σ q)) := fun q hq => by
    rw [compl_union_eq]; exact inL_substV (hσ q hq)
  refine ⟨hadm, gen_congr fun w hw q hq => ?_⟩
  set g := gpt Q σ w
  have hg : g ∈ Mods (gen κ Q σ) := gpt_mem hσ hκ hw
  have hg' : upd g (↑R) y ∈ Mods (gen κ Q σ) := by
    rw [hax, Mods_Cn]
    rintro γ ⟨hγA, hγL⟩
    exact (sat_upd_of_compl hγL).2 (hg γ hγA)
  have e := (mem_Mods_gen.1 hg').2 q hq
  have hqR : q ∉ (↑R : Set P) := fun h => Finset.disjoint_left.1 hQR hq h
  rw [upd_apply_of_not_mem hqR, ← sat_substV] at e
  have e' := (mem_Mods_gen.1 hg).2 q hq
  rw [e', sat_gpt_of_compl (hσ q hq), sat_gpt_of_compl ((hadm q hq).mono ?_)] at e
  · exact e
  · intro p hp; simp only [Finset.coe_union, compl_union, mem_inter_iff] at hp; exact hp.1

end canonCD


/-! ### `κ`-probabilities on sub-languages -/

/-- `p` is a `κ`-probability on `L(V)`. -/
structure KProb (κ : Fml P) (V : Set P) (p : Fml P → ℝ) : Prop where
  nonneg : ∀ φ, InL V φ → 0 ≤ p φ
  top : p ⊤ = 1
  congr : ∀ φ ψ, InL V φ → InL V ψ → (∀ w, Sat w κ → (Sat w φ ↔ Sat w ψ)) → p φ = p ψ
  add : ∀ φ ψ, InL V φ → InL V ψ → (∀ w, Sat w κ → ¬ (Sat w φ ∧ Sat w ψ)) →
    p (φ ⋎ ψ) = p φ + p ψ

/-- A `κ`-partition. -/
def KPart (κ : Fml P) {n : ℕ} (φ : Fin n → Fml P) : Prop :=
  (∀ w, Sat w κ → ∃ i, Sat w (φ i)) ∧ ∀ i j, i ≠ j → ∀ w, Sat w κ → ¬ (Sat w (φ i) ∧ Sat w (φ j))

/-- `p` is finely ranged on `L(V)`. -/
def KFine (κ : Fml P) (V : Set P) (p : Fml P → ℝ) : Prop :=
  ∀ ε > 0, ∃ (n : ℕ) (φ : Fin n → Fml P), (∀ i, InL V (φ i)) ∧ KPart κ φ ∧ ∀ i, p (φ i) < ε

namespace KProb
variable {κ : Fml P} {V : Set P} {p : Fml P → ℝ} (hp : KProb κ V p) {φ ψ : Fml P}
include hp

theorem congr' (hφ : InL V φ) (hψ : InL V ψ) (h : ∀ w, Sat w κ → (Sat w φ ↔ Sat w ψ)) : p φ = p ψ :=
  hp.congr φ ψ hφ hψ h

theorem bot : p ⊥ = 0 := by
  have h := hp.add ⊤ ⊥ inL_top inL_bot (by simp)
  rw [hp.congr' (by simp) inL_top (by simp)] at h; linarith

theorem eq_zero (hφ : InL V φ) (h : ∀ w, Sat w κ → ¬ Sat w φ) : p φ = 0 := by
  rw [hp.congr' hφ inL_bot fun w hw => by simp [h w hw], hp.bot]

theorem split (hφ : InL V φ) (hψ : InL V ψ) : p φ = p (φ ⋏ ψ) + p (φ ⋏ ∼ψ) := by
  rw [← hp.add _ _ (by simp [hφ, hψ]) (by simp [hφ, hψ]) (by simp +contextual)]
  exact hp.congr' hφ (by simp [hφ, hψ]) fun w _ => by simp; tauto

theorem mono (hφ : InL V φ) (hψ : InL V ψ) (h : ∀ w, Sat w κ → Sat w φ → Sat w ψ) : p φ ≤ p ψ := by
  have e₁ := hp.split hψ hφ
  have e₂ : p (ψ ⋏ φ) = p φ := hp.congr' ⟨hψ, hφ⟩ hφ fun w hw =>
    ⟨fun h' => (sat_conj.1 h').2, fun h' => sat_conj.2 ⟨h w hw h', h'⟩⟩
  have e₃ := hp.nonneg (ψ ⋏ ∼φ) ⟨hψ, hφ⟩
  linarith

theorem neg (hφ : InL V φ) : p (∼φ) = 1 - p φ := by
  have h := hp.add φ (∼φ) hφ hφ (fun w _ h' => (sat_neg.1 h'.2) h'.1)
  rw [hp.congr' (inL_disj.2 ⟨hφ, inL_neg.2 hφ⟩) inL_top (fun w _ => by simp [em]), hp.top] at h; linarith

theorem le_one (hφ : InL V φ) : p φ ≤ 1 := by
  have := hp.nonneg _ ((inL_neg).2 hφ); rw [hp.neg hφ] at this; linarith

/-- Finite additivity. -/
theorem sum_eq {ι : Type*} {s : Finset ι} {f : ι → Fml P} (hf : ∀ i ∈ s, InL V (f i))
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ w, Sat w κ → ¬ (Sat w (f i) ∧ Sat w (f j)))
    (hφ : InL V φ) (hcov : ∀ w, Sat w κ → (Sat w φ ↔ ∃ i ∈ s, Sat w (f i))) :
    p φ = ∑ i ∈ s, p (f i) := by
  induction s using Finset.induction_on generalizing φ with
  | empty => simp only [Finset.sum_empty]; exact hp.eq_zero hφ fun w hw h => by simpa using (hcov w hw).1 h
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    have hfs : ∀ i ∈ s, InL V (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hB := inL_bigDisj (V := V) hfs
    rw [← ih hfs (fun i hi j hj => hdis i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      hB (fun w _ => by simp), ← hp.add _ _ (hf a (Finset.mem_insert_self a s)) hB ?_]
    · exact hp.congr' hφ (by simp [hf a (Finset.mem_insert_self a s), hB]) fun w hw => by
        rw [hcov w hw]; simp
    · intro w hw ⟨h₁, h₂⟩
      obtain ⟨j, hj, h₃⟩ := sat_bigDisj.1 h₂
      exact hdis a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
        (fun e => has (e ▸ hj)) w hw ⟨h₁, h₃⟩

end KProb

/-! ### Outcome events and values -/

section Val
variable {κ ψ φ : Fml P} {V : Set P} {p : Fml P → ℝ} {Q R : Finset P} {σ ρ : P → Fml P}
  {T T₀ : Finset P} {w : World P}

/-- `V_{u,p}(⟨κ, σ⟩) := ∑_{T ⊆ Q} u(T) p(τ_T[σ])`. -/
def Val (Q : Finset P) (u : Finset P → ℝ) (p : Fml P → ℝ) (σ : P → Fml P) : ℝ :=
  ∑ T ∈ Q.powerset, u T * p (evt Q σ T)

theorem evt_unique {T T' : Finset P} (hT : T ⊆ Q) (hT' : T' ⊆ Q) (h₁ : Sat w (evt Q σ T))
    (h₂ : Sat w (evt Q σ T')) : T = T' := by
  rw [sat_evt] at h₁ h₂
  ext q; constructor
  · intro hq; exact (h₂ q (hT hq)).1 ((h₁ q (hT hq)).2 hq)
  · intro hq; exact (h₁ q (hT' hq)).1 ((h₂ q (hT' hq)).2 hq)

theorem sat_evt_filter : Sat w (evt Q σ (Q.filter fun q => Sat w (σ q))) := by
  rw [sat_evt]; intro q hq; simp [hq]

/-- `{τ_T[σ]}_{T ⊆ Q}` is a partition: `p(φ) = ∑_T p(φ ∧ τ_T[σ])`. -/
theorem KProb.sum_evt (hp : KProb κ V p) (hφ : InL V φ) (hσ : Adm V Q σ) :
    ∑ T ∈ Q.powerset, p (φ ⋏ evt Q σ T) = p φ := by
  refine (hp.sum_eq (fun T _ => by simp [hφ, inL_evt hσ]) ?_ hφ fun w _ => ?_).symm
  · intro T hT T' hT' hne w _ ⟨h₁, h₂⟩
    exact hne (evt_unique (Finset.mem_powerset.1 hT) (Finset.mem_powerset.1 hT') h₁.2 h₂.2)
  · exact ⟨fun h => ⟨_, Finset.mem_powerset.2 (Finset.filter_subset _ _), h, sat_evt_filter⟩,
      fun ⟨_, _, h, _⟩ => h⟩

theorem sat_evt_cstF (hT : T ⊆ Q) (hT₀ : T₀ ⊆ Q) : Sat w (evt Q (cstF T₀) T) ↔ T = T₀ := by
  rw [sat_evt]; simp only [sat_cstF]
  constructor
  · intro h; ext q; constructor
    · intro hq; exact (h q (hT hq)).2 hq
    · intro hq; exact (h q (hT₀ hq)).1 hq
  · rintro rfl q _; exact Iff.rfl

theorem KProb.evt_cstF (hp : KProb κ V p) (hφ : InL V φ) (hT : T ⊆ Q) (hT₀ : T₀ ⊆ Q) :
    p (φ ⋏ evt Q (cstF T₀) T) = if T = T₀ then p φ else 0 := by
  have hL : InL V (φ ⋏ evt Q (cstF T₀) T) := by simp [hφ, inL_evt (adm_cstF (V := V))]
  split_ifs with h
  · exact hp.congr' hL hφ fun w _ => by simp [(sat_evt_cstF hT hT₀).2 h]
  · exact hp.eq_zero hL fun w _ hw => h ((sat_evt_cstF hT hT₀).1 (sat_conj.1 hw).2)

theorem KProb.val_cstF (hp : KProb κ V p) (u : Finset P → ℝ) (hT₀ : T₀ ⊆ Q) :
    Val Q u p (cstF T₀) = u T₀ := by
  unfold Val
  rw [Finset.sum_eq_single T₀]
  · have h1 := hp.evt_cstF (φ := ⊤) inL_top hT₀ hT₀
    rw [ite_eq_left rfl, hp.top] at h1
    have h2 : p (evt Q (cstF T₀) T₀) = p (⊤ ⋏ evt Q (cstF T₀) T₀) :=
      hp.congr' (inL_evt adm_cstF) (inL_conj.2 ⟨inL_top, inL_evt adm_cstF⟩) fun w _ => by simp
    rw [h2, h1, mul_one]
  · intro T hT hne
    have h1 := hp.evt_cstF (φ := ⊤) inL_top (Finset.mem_powerset.1 hT) hT₀
    rw [ite_eq_right hne] at h1
    have h2 : p (evt Q (cstF T₀) T) = p (⊤ ⋏ evt Q (cstF T₀) T) :=
      hp.congr' (inL_evt adm_cstF) (inL_conj.2 ⟨inL_top, inL_evt adm_cstF⟩) fun w _ => by simp
    rw [h2, h1, mul_zero]
  · intro h; exact absurd (Finset.mem_powerset.2 hT₀) h

theorem sat_evt_mixF : Sat w (evt Q (mixF ψ σ ρ) T) ↔
    (Sat w ψ ∧ Sat w (evt Q σ T)) ∨ (¬ Sat w ψ ∧ Sat w (evt Q ρ T)) := by
  by_cases h : Sat w ψ <;> simp [sat_evt, h]

theorem KProb.evt_mixF (hp : KProb κ V p) (hψ : InL V ψ) (hσ : Adm V Q σ) (hρ : Adm V Q ρ) (T : Finset P) :
    p (evt Q (mixF ψ σ ρ) T) = p (ψ ⋏ evt Q σ T) + p (∼ψ ⋏ evt Q ρ T) := by
  rw [← hp.add _ _ (by simp [hψ, inL_evt hσ]) (by simp [hψ, inL_evt hρ]) (by simp +contextual)]
  exact hp.congr' (inL_evt (adm_mixF hψ hσ hρ)) (by simp [hψ, inL_evt hσ, inL_evt hρ])
    fun w _ => by rw [sat_evt_mixF]; simp

theorem KProb.val_mixF (hp : KProb κ V p) (u : Finset P → ℝ) (hψ : InL V ψ) (hσ : Adm V Q σ)
    (hρ : Adm V Q ρ) : Val Q u p (mixF ψ σ ρ) =
      ∑ T ∈ Q.powerset, u T * p (ψ ⋏ evt Q σ T) + ∑ T ∈ Q.powerset, u T * p (∼ψ ⋏ evt Q ρ T) := by
  unfold Val; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [hp.evt_mixF hψ hσ hρ, mul_add]

/-- The value of the outcome on `ψ` and of `⟨κ, ρ⟩` off it. -/
theorem KProb.val_mixF_cstF (hp : KProb κ V p) (u : Finset P → ℝ) (hψ : InL V ψ) (hρ : Adm V Q ρ)
    (hT₀ : T₀ ⊆ Q) : Val Q u p (mixF ψ (cstF T₀) ρ) =
      u T₀ * p ψ + ∑ T ∈ Q.powerset, u T * p (∼ψ ⋏ evt Q ρ T) := by
  rw [hp.val_mixF u hψ adm_cstF hρ, Finset.sum_eq_single T₀]
  · rw [hp.evt_cstF hψ hT₀ hT₀, ite_eq_left rfl]
  · intro T hT hne; rw [hp.evt_cstF hψ (Finset.mem_powerset.1 hT) hT₀, ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_powerset.2 hT₀) h

end Val

/-! ### Lemma `fine` -/

/-- `w` with the variables of `R` set to true exactly on `S`. -/
def ind (S : Finset P) : World P := fun p => decide (p ∈ S)

/-- Lemma `fine`. -/
theorem KFine.restrict {κ : Fml P} {V : Set P} {R : Finset P} {p : Fml P → ℝ} (hRV : ↑R ⊆ V)
    (hκ : InL (V \ ↑R) κ) (hp : KProb κ V p) (hf : KFine κ V p) : KFine κ (V \ ↑R) p := by
  intro ε hε
  set k : ℕ := R.powerset.card
  have hk : (0 : ℝ) < k := by exact_mod_cast Finset.card_pos.2 ⟨∅, Finset.empty_mem_powerset R⟩
  obtain ⟨m, φ, hφV, ⟨hcov, hdis⟩, hφε⟩ := hf (ε / k) (div_pos hε hk)
  -- `β g := ⋀_{S ⊆ R} φ_{g S}[S/R]`
  let G := R.powerset → Fin m
  let β : G → Fml P := fun g => bigConj Finset.univ fun S => substV (↑R) (ind S.1) (φ (g S))
  let e := Fintype.equivFin G
  have hκR : InL (↑R)ᶜ κ := InL.mono (V := V \ ↑R) (V' := (↑R)ᶜ) (fun x hx => hx.2) hκ
  have hupd : ∀ w, Sat w κ → ∀ S : Finset P, Sat (upd w R (ind S)) κ := fun w hw S =>
    (sat_upd_of_compl hκR).2 hw
  have hβL : ∀ g, InL (V \ ↑R) (β g) := fun g => inL_bigConj fun S _ => inL_substV (hφV _)
  refine ⟨Fintype.card G, fun i => β (e.symm i), fun i => hβL _, ⟨fun w hw => ?_, fun i j hij w hw ⟨h₁, h₂⟩ => ?_⟩,
    fun i => ?_⟩
  · -- exhaustive
    have : ∀ S : R.powerset, ∃ j, Sat (upd w R (ind S.1)) (φ j) := fun S => hcov _ (hupd w hw S.1)
    choose g hg using this
    refine ⟨e g, ?_⟩
    simp only [Equiv.symm_apply_apply, β, sat_bigConj, Finset.mem_univ, true_implies]
    exact fun S => sat_substV.2 (hg S)
  · -- disjoint
    have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
    obtain ⟨S, hS⟩ := Function.ne_iff.1 hne
    simp only [β, sat_bigConj, Finset.mem_univ, true_implies] at h₁ h₂
    exact hdis _ _ hS _ (hupd w hw S.1) ⟨sat_substV.1 (h₁ S), sat_substV.1 (h₂ S)⟩
  · -- small
    set g := e.symm i
    have hβV : InL V (β g) := InL.mono (V := V \ ↑R) (V' := V) (fun x hx => hx.1) (hβL g)
    have hRV' : Adm V R (fun r => var r) := fun r hr => hRV hr
    have hupdS : ∀ (S : Finset P) (w : World P), Sat w (evt R (fun r => var r) S) → upd w R (ind S) = w :=
      fun S w h => funext fun x => by
        by_cases hx : x ∈ R
        · rw [upd_apply_of_mem (Finset.mem_coe.2 hx)]
          have := (sat_evt.1 h) x hx
          simp only [sat_var] at this
          exact (Bool.eq_iff_iff.2 (by simpa [ind] using this.symm))
        · rw [upd_apply_of_not_mem (by simpa using hx)]
    rw [← hp.sum_evt hβV hRV', ← Finset.sum_coe_sort R.powerset]
    calc ∑ S : R.powerset, p (β g ⋏ evt R (fun r => var r) S.1)
        ≤ ∑ S : R.powerset, p (φ (g S)) := Finset.sum_le_sum fun S _ => by
          have hτ : InL V (evt R (fun r => var r) S.1) := inL_evt hRV'
          have hmid : InL V (φ (g S) ⋏ evt R (fun r => var r) S.1) := inL_conj.2 ⟨hφV _, hτ⟩
          refine le_trans (hp.mono (inL_conj.2 ⟨hβV, hτ⟩) hmid fun w _ hw => ?_)
            (hp.mono hmid (hφV _) fun w _ hw => (sat_conj.1 hw).1)
          obtain ⟨hwβ, hwτ⟩ := sat_conj.1 hw
          refine sat_conj.2 ⟨?_, hwτ⟩
          have := sat_substV.1 ((sat_bigConj.1 hwβ) S (Finset.mem_univ _))
          rwa [hupdS S.1 w hwτ] at this
      _ < ∑ S : R.powerset, ε / k :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨∅, Finset.empty_mem_powerset R⟩, Finset.mem_univ _⟩
            fun S _ => hφε _
      _ = ε := by
          have hk' : ((R.powerset.card : ℕ) : ℝ) = k := rfl
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hk']
          field_simp


/-! ### Lemma `local`: transport to Kopylov's setting -/

section Transport

variable {pref : Set (Set (Fml P)) → Set (Fml P) → Set (Fml P) → Prop}

/-- States of the transport: the models of `κ`. -/
abbrev KS (κ : Fml P) : Type u := {w : World P // Sat w κ}

/-- Outcomes of the transport: the subsets `T ⊆ Q` (the variables made true). -/
abbrev KX (Q : Finset P) : Type u := Q.powerset

/-- `[ψ]`: the models of `κ` satisfying `ψ`. -/
def sem (κ ψ : Fml P) : Set (KS κ) := {w | Sat w.1 ψ}

/-- Risky events: `{[ψ] : ψ ∈ L(V)}`. -/
def KR (κ : Fml P) (V : Set P) : Set (Set (KS κ)) := {E | ∃ ψ, InL V ψ ∧ E = sem κ ψ}

/-- The act of `⟨κ, σ⟩`. -/
def gact (κ : Fml P) (Q : Finset P) (σ : P → Fml P) : KS κ → KX Q :=
  fun w => ⟨Q.filter fun q => Sat w.1 (σ q), Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩

/-- The preference induced on acts. -/
def kpref (pref : Set (Set (Fml P)) → Set (Fml P) → Set (Fml P) → Prop) (κ : Fml P) (Q : Finset P)
    (V : Set P) : (KS κ → KX Q) → (KS κ → KX Q) → Prop :=
  fun f g => ∃ σ σ', Adm V Q σ ∧ Adm V Q σ' ∧ f = gact κ Q σ ∧ g = gact κ Q σ' ∧
    pref (canon κ Q) (gen κ Q σ) (gen κ Q σ')

/-- The probability induced on risky events. -/
def pK (κ : Fml P) (V : Set P) (p : Fml P → ℝ) (E : Set (KS κ)) : ℝ :=
  if h : ∃ ψ, InL V ψ ∧ E = sem κ ψ then p h.choose else 0

/-- `(u, p)` represents `≿_{𝒜(κ, Q)}` on `{⟨κ, σ⟩ : σ ∈ L(V)^Q}` (the representation of Lemma
`local`, restricted to `𝒜_Φ` for `Φ = L(V)`). -/
def RepOn (pref : Set (Set (Fml P)) → Set (Fml P) → Set (Fml P) → Prop) (κ : Fml P) (Q : Finset P)
    (V : Set P) (u : Finset P → ℝ) (p : Fml P → ℝ) : Prop :=
  (∃ T ∈ Q.powerset, ∃ T' ∈ Q.powerset, u T ≠ u T') ∧ KProb κ V p ∧ KFine κ V p ∧
  ∀ σ σ', Adm V Q σ → Adm V Q σ' →
    (pref (canon κ Q) (gen κ Q σ) (gen κ Q σ') ↔ Val Q u p σ' ≤ Val Q u p σ)

/-- The representation of Lemma `local` for `𝒜(κ, Q)`. -/
abbrev IsRep (pref : Set (Set (Fml P)) → Set (Fml P) → Set (Fml P) → Prop) (κ : Fml P)
    (Q : Finset P) (u : Finset P → ℝ) (p : Fml P → ℝ) : Prop :=
  RepOn pref κ Q (↑Q)ᶜ u p

variable {κ ψ φ : Fml P} {Q : Finset P} {V : Set P} {σ σ' ρ : P → Fml P} {p : Fml P → ℝ}
  {u : Finset P → ℝ}

@[simp] theorem mem_sem {w : KS κ} : w ∈ sem κ ψ ↔ Sat w.1 ψ := Iff.rfl

theorem sem_eq_iff : sem κ φ = sem κ ψ ↔ ∀ w, Sat w κ → (Sat w φ ↔ Sat w ψ) := by
  constructor
  · intro h w hw; exact Set.ext_iff.1 h ⟨w, hw⟩
  · intro h; ext w; exact h w.1 w.2

theorem isAlgebra_KR : Kopylov.IsAlgebra (KR κ V) where
  univ_mem := ⟨⊤, inL_top, by ext; simp [sem]⟩
  compl_mem := by rintro _ ⟨ψ, hψ, rfl⟩; exact ⟨∼ψ, hψ, by ext; simp [sem]⟩
  union_mem := by
    rintro _ ⟨ψ, hψ, rfl⟩ _ ⟨φ, hφ, rfl⟩; exact ⟨ψ ⋎ φ, ⟨hψ, hφ⟩, by ext; simp [sem]⟩

theorem gact_preimage (σ : P → Fml P) (T : KX Q) : gact κ Q σ ⁻¹' {T} = sem κ (evt Q σ T.1) := by
  ext w
  simp only [mem_preimage, mem_singleton_iff, mem_sem, sat_evt, Subtype.ext_iff, gact]
  have hT := Finset.mem_powerset.1 T.2
  constructor
  · intro h q hq; rw [← h]; simp [hq]
  · intro h; ext q; simp only [Finset.mem_filter]; constructor
    · rintro ⟨hq, hs⟩; exact (h q hq).1 hs
    · intro hq; exact ⟨hT hq, (h q (hT hq)).2 hq⟩

theorem isAct_gact (hσ : Adm V Q σ) : Kopylov.IsAct (KR κ V) (gact κ Q σ) :=
  fun T => ⟨_, inL_evt hσ, gact_preimage σ T⟩

theorem gen_eq_of_gact (h : gact κ Q σ = gact κ Q ρ) : gen κ Q σ = gen κ Q ρ := by
  refine gen_congr fun w hw q hq => ?_
  have := Finset.ext_iff.1 (congrArg Subtype.val (congrFun h ⟨w, hw⟩)) q
  simpa [gact, hq] using this

theorem exists_gact {f : KS κ → KX Q} (hf : Kopylov.IsAct (KR κ V) f) :
    ∃ σ, Adm V Q σ ∧ f = gact κ Q σ := by
  choose ψ hψ hψe using hf
  refine ⟨fun q => bigDisj (Finset.univ.filter fun T : KX Q => q ∈ T.1) ψ,
    fun q _ => inL_bigDisj fun T _ => hψ T, ?_⟩
  have hmem : ∀ w T, Sat w.1 (ψ T) ↔ f w = T := fun w T => by
    rw [← mem_sem (κ := κ), ← hψe T]; rfl
  funext w
  apply Subtype.ext
  ext q
  simp only [gact, Finset.mem_filter, sat_bigDisj, Finset.mem_univ, true_and, hmem]
  constructor
  · intro hq; exact ⟨(Finset.mem_powerset.1 (f w).2) hq, f w, hq, rfl⟩
  · rintro ⟨-, T, hqT, rfl⟩; exact hqT

theorem mix_eq {f g : KS κ → KX Q} (hf : f = gact κ Q σ) (hg : g = gact κ Q ρ) :
    Kopylov.mix f (sem κ ψ) g = gact κ Q (mixF ψ σ ρ) := by
  subst hf hg
  funext w
  by_cases h : Sat w.1 ψ
  · simp only [Kopylov.mix, mem_sem, h, ite_true]; apply Subtype.ext; simp [gact, h]
  · simp only [Kopylov.mix, mem_sem, h, ite_false]; apply Subtype.ext; simp [gact, h]

theorem const_gact (T : KX Q) : (fun _ : KS κ => T) = gact κ Q (cstF T.1) := by
  funext w; apply Subtype.ext
  ext q; simp only [gact, sat_cstF, Finset.mem_filter]
  exact ⟨fun h => ⟨Finset.mem_powerset.1 T.2 h, h⟩, fun h => h.2⟩

theorem kpref_eq {f g : KS κ → KX Q} (hf : f = gact κ Q σ) (hg : g = gact κ Q σ')
    (hσ : Adm V Q σ) (hσ' : Adm V Q σ') :
    kpref pref κ Q V f g ↔ pref (canon κ Q) (gen κ Q σ) (gen κ Q σ') := by
  subst hf hg
  constructor
  · rintro ⟨ρ, ρ', -, -, h₁, h₂, h⟩
    rwa [gen_eq_of_gact h₁, gen_eq_of_gact h₂]
  · intro h; exact ⟨σ, σ', hσ, hσ', rfl, rfl, h⟩

theorem pK_sem (hp : KProb κ V p) (hψ : InL V ψ) : pK κ V p (sem κ ψ) = p ψ := by
  have h : ∃ φ, InL V φ ∧ sem κ ψ = sem κ φ := ⟨ψ, hψ, rfl⟩
  rw [pK, dite_eq_left h]
  obtain ⟨hφ, he⟩ := h.choose_spec
  exact hp.congr' hφ hψ fun w hw => (sem_eq_iff.1 he w hw).symm

theorem eu_gact {u' : KX Q → ℝ} {p' : Set (KS κ) → ℝ} (σ : P → Fml P) :
    Kopylov.EU u' p' (gact κ Q σ) = ∑ T : KX Q, u' T * p' (sem κ (evt Q σ T.1)) := by
  unfold Kopylov.EU
  exact Finset.sum_congr rfl fun T _ => by rw [gact_preimage]

theorem eu_gact_K (hp : KProb κ V p) (hσ : Adm V Q σ) (u : Finset P → ℝ) :
    Kopylov.EU (fun T : KX Q => u T.1) (pK κ V p) (gact κ Q σ) = Val Q u p σ := by
  rw [eu_gact, Val, ← Finset.sum_coe_sort Q.powerset]
  exact Finset.sum_congr rfl fun T _ => by rw [pK_sem hp (inL_evt hσ)]

theorem isProb_pK (hp : KProb κ V p) : Kopylov.IsProb (KR κ V) (pK κ V p) where
  nonneg := by rintro _ ⟨ψ, hψ, rfl⟩; rw [pK_sem hp hψ]; exact hp.nonneg ψ hψ
  univ := by
    have : (univ : Set (KS κ)) = sem κ ⊤ := by ext; simp [sem]
    rw [this, pK_sem hp inL_top, hp.top]
  add := by
    rintro _ ⟨ψ, hψ, rfl⟩ _ ⟨φ, hφ, rfl⟩ hd
    have : sem κ ψ ∪ sem κ φ = sem κ (ψ ⋎ φ) := by ext; simp [sem]
    rw [this, pK_sem hp (ψ := ψ ⋎ φ) ⟨hψ, hφ⟩, pK_sem hp hψ, pK_sem hp hφ]
    exact hp.add ψ φ hψ hφ fun w hw ⟨h₁, h₂⟩ =>
      Set.disjoint_left.1 hd (show (⟨w, hw⟩ : KS κ) ∈ sem κ ψ from h₁) h₂

theorem fine_pK (hp : KProb κ V p) (hf : KFine κ V p) :
    Kopylov.FinelyRanged (KR κ V) (pK κ V p) := by
  intro ε hε
  obtain ⟨n, φ, hφV, ⟨hcov, hdis⟩, hφε⟩ := hf ε hε
  refine ⟨n, fun i => sem κ (φ i), ⟨fun i => ⟨φ i, hφV i, rfl⟩, fun i j hij =>
    Set.disjoint_left.2 fun w h₁ h₂ => hdis i j hij w.1 w.2 ⟨h₁, h₂⟩, fun w => hcov w.1 w.2⟩,
    fun i => by rw [pK_sem hp (hφV i)]; exact hφε i⟩

/-- A canonical representation yields one in Kopylov's setting. -/
theorem RepOn.toK (h : RepOn pref κ Q V u p) :
    (∃ x y : KX Q, u x.1 ≠ u y.1) ∧ Kopylov.IsProb (KR κ V) (pK κ V p) ∧
      Kopylov.FinelyRanged (KR κ V) (pK κ V p) ∧
      Kopylov.Represents (KR κ V) (kpref pref κ Q V) (fun T : KX Q => u T.1) (pK κ V p) := by
  obtain ⟨⟨T, hT, T', hT', hne⟩, hp, hf, hrep⟩ := h
  refine ⟨⟨⟨T, hT⟩, ⟨T', hT'⟩, hne⟩, isProb_pK hp, fine_pK hp hf, fun f g hf' hg' => ?_⟩
  obtain ⟨σ, hσ, rfl⟩ := exists_gact hf'
  obtain ⟨σ', hσ', rfl⟩ := exists_gact hg'
  rw [kpref_eq rfl rfl hσ hσ', hrep σ σ' hσ hσ', eu_gact_K hp hσ, eu_gact_K hp hσ']

/-- A representation in Kopylov's setting yields a canonical one. -/
theorem RepOn.ofK {u' : KX Q → ℝ} {p' : Set (KS κ) → ℝ} (hnc : ∃ x y, u' x ≠ u' y)
    (hpr : Kopylov.IsProb (KR κ V) p') (hfine : Kopylov.FinelyRanged (KR κ V) p')
    (hrep : Kopylov.Represents (KR κ V) (kpref pref κ Q V) u' p') :
    RepOn pref κ Q V (fun T => if h : T ∈ Q.powerset then u' ⟨T, h⟩ else 0) (fun φ => p' (sem κ φ)) := by
  set u : Finset P → ℝ := fun T => if h : T ∈ Q.powerset then u' ⟨T, h⟩ else 0
  have hu : ∀ T : KX Q, u T.1 = u' T := fun T => by simp only [u, dite_eq_left T.2]
  have hsemR : ∀ φ, InL V φ → sem κ φ ∈ KR κ V := fun φ hφ => ⟨φ, hφ, rfl⟩
  have hp : KProb κ V (fun φ => p' (sem κ φ)) :=
    { nonneg := fun φ hφ => hpr.nonneg _ (hsemR φ hφ)
      top := by
        have : sem κ (⊤ : Fml P) = univ := by ext; simp [sem]
        simp only [this, hpr.univ]
      congr := fun φ ψ _ _ h => by simp only [sem_eq_iff.2 h]
      add := fun φ ψ hφ hψ hd => by
        have : sem κ (φ ⋎ ψ) = sem κ φ ∪ sem κ ψ := by ext; simp [sem]
        simp only [this]
        exact hpr.add _ (hsemR φ hφ) _ (hsemR ψ hψ)
          (Set.disjoint_left.2 fun w h₁ h₂ => hd w.1 w.2 ⟨h₁, h₂⟩) }
  have hval : ∀ σ, Kopylov.EU u' p' (gact κ Q σ) = Val Q u (fun φ => p' (sem κ φ)) σ := fun σ => by
    rw [eu_gact, Val, ← Finset.sum_coe_sort Q.powerset]
    exact Finset.sum_congr rfl fun T _ => by rw [hu T]
  refine ⟨?_, hp, ?_, fun σ σ' hσ hσ' => ?_⟩
  · obtain ⟨x, y, hxy⟩ := hnc
    exact ⟨x.1, x.2, y.1, y.2, by rwa [hu, hu]⟩
  · intro ε hε
    obtain ⟨n, E, ⟨hER, hdis, hcov⟩, hEε⟩ := hfine ε hε
    choose φ hφV hφE using hER
    refine ⟨n, φ, hφV, ⟨fun w hw => ?_, fun i j hij w hw ⟨h₁, h₂⟩ => ?_⟩, fun i => ?_⟩
    · obtain ⟨i, hi⟩ := hcov ⟨w, hw⟩
      rw [hφE i] at hi; exact ⟨i, hi⟩
    · have := hdis i j hij
      rw [hφE i, hφE j] at this
      exact Set.disjoint_left.1 this (show (⟨w, hw⟩ : KS κ) ∈ sem κ (φ i) from h₁) h₂
    · change p' (sem κ (φ i)) < ε
      rw [← hφE i]; exact hEε i
  · rw [← kpref_eq (pref := pref) (κ := κ) rfl rfl hσ hσ', hrep _ _ (isAct_gact hσ) (isAct_gact hσ'), hval, hval]

/-- Uniqueness part of Lemma `local` (Kopylov's uniqueness, transported). -/
theorem RepOn.unique (hK : Kopylov.Theorem31.{u, u}) {u' : Finset P → ℝ} {p' : Fml P → ℝ}
    (h₁ : RepOn pref κ Q V u p) (h₂ : RepOn pref κ Q V u' p') :
    (∀ φ, InL V φ → p' φ = p φ) ∧ ∃ a b : ℝ, 0 < a ∧ ∀ T ∈ Q.powerset, u' T = a * u T + b := by
  obtain ⟨n₁, pr₁, f₁, r₁⟩ := h₁.toK
  obtain ⟨n₂, pr₂, f₂, r₂⟩ := h₂.toK
  obtain ⟨hpp, a, b, ha, hab⟩ := (hK (KS κ) (KX Q) (KR κ V) (kpref pref κ Q V) isAlgebra_KR).2
    _ _ _ _ n₁ n₂ pr₁ f₁ pr₂ f₂ r₁ r₂
  refine ⟨fun φ hφ => ?_, a, b, ha, fun T hT => hab ⟨T, hT⟩⟩
  have := hpp _ ⟨φ, hφ, rfl⟩
  rwa [pK_sem h₂.2.1 hφ, pK_sem h₁.2.1 hφ] at this

end Transport

variable {pref : Set (Set (Fml P)) → Set (Fml P) → Set (Fml P) → Prop}

/-! ### The sure-thing principle -/

theorem cond_eq_right {𝒜 : Set (Set (Fml P))} [DecisionProblem 𝒜] {A B : Set (Fml P)} {σ : Fml P}
    (hA : A ∈ 𝒜) (hB : B ∈ 𝒜) (h : ∼σ ∈ ctx 𝒜) : A ◃σ▹ B = B := by
  rw [← cond_neg (A := B) (B := A)]; exact cond_of_mem_ctx hB hA h

/-- P2 implies the sure-thing principle in every `𝒜 ∈ 𝔇`. -/
theorem stp (hA : SEUAxioms pref) {𝒜 : Set (Set (Fml P))} [InD 𝒜] {σ : Fml P} (hσ : σ ∈ events 𝒜)
    {A B D E : Set (Fml P)} (hA' : A ∈ 𝒜) (hB : B ∈ 𝒜) (hD : D ∈ 𝒜) (hE : E ∈ 𝒜) :
    pref 𝒜 (A ◃σ▹ D) (B ◃σ▹ D) ↔ pref 𝒜 (A ◃σ▹ E) (B ◃σ▹ E) := by
  by_cases hc : ∼σ ∈ ctx 𝒜
  · rw [cond_eq_right hA' hD hc, cond_eq_right hB hD hc, cond_eq_right hA' hE hc, cond_eq_right hB hE hc]
    have hr : ∀ X ∈ 𝒜, pref 𝒜 X X := fun X hX => ((hA.order 𝒜).1 X hX X hX).elim id id
    exact ⟨fun _ => hr E hE, fun _ => hr D hD⟩
  · rw [← hA.update 𝒜 σ hσ hc A hA' B hB D hD, hA.update 𝒜 σ hσ hc A hA' B hB E hE]

theorem pref_refl (hA : SEUAxioms pref) {𝒜 : Set (Set (Fml P))} [InD 𝒜] {X : Set (Fml P)} (hX : X ∈ 𝒜) :
    pref 𝒜 X X := ((hA.order 𝒜).1 X hX X hX).elim id id

/-- In a trivial problem every action is weakly preferred to every other. -/
theorem pref_of_trivial (hA : SEUAxioms pref) {𝒜 : Set (Set (Fml P))} [InD 𝒜]
    (ht : ¬ NonTrivial pref 𝒜) {X Y : Set (Fml P)} (hX : X ∈ 𝒜) (hY : Y ∈ 𝒜) : pref 𝒜 X Y := by
  rcases (hA.order 𝒜).1 X hX Y hY with h | h
  · exact h
  · by_contra h'; exact ht ⟨Y, hY, X, hX, h, h'⟩

/-! ### Outcomes and constant actions of `𝒜(κ, Q)` -/

/-- `T ⊆ Q` as an outcome. -/
def outOf (𝒜 : Set (Set (Fml P))) (T : Finset P) : Outcome 𝒜 := fun q => decide (q.1 ∈ T)

/-- An outcome as the set `T ⊆ Q` of variables it makes true. -/
def toT (𝒜 : Set (Set (Fml P))) (Q : Finset P) (x : Outcome 𝒜) : Finset P :=
  Q.filter fun p => ∃ hp : p ∈ outVars 𝒜, x ⟨p, hp⟩ = true

section canonOut
variable {κ : Fml P} {Q : Finset P}

theorem toT_subset (x : Outcome (canon κ Q)) : toT (canon κ Q) Q x ⊆ Q := Finset.filter_subset _ _

theorem toT_outOf (h : Good κ Q) {T : Finset P} (hT : T ⊆ Q) : toT (canon κ Q) Q (outOf _ T) = T := by
  have hO := outVars_canon h
  ext p; simp only [toT, outOf, Finset.mem_filter, decide_eq_true_iff]
  constructor
  · rintro ⟨-, -, hp⟩; exact hp
  · intro hp; exact ⟨hT hp, by rw [hO]; exact hT hp, hp⟩

theorem outOf_toT (h : Good κ Q) (x : Outcome (canon κ Q)) : outOf _ (toT (canon κ Q) Q x) = x := by
  have hO := outVars_canon h
  funext q
  have hq : q.1 ∈ Q := (Set.ext_iff.1 hO q.1).1 q.2
  simp only [outOf, toT, Finset.mem_filter, hq, true_and]
  cases hx : x q
  · simp only [decide_eq_false_iff_not]; rintro ⟨_, h'⟩; rw [hx] at h'; exact absurd h' (by simp)
  · simp only [decide_eq_true_iff]; exact ⟨q.2, hx⟩

/-- The constant action `x` of `𝒜(κ, Q)` is `⟨κ, cstF T⟩` for the set `T` of variables made true. -/
theorem cst_canon (h : Good κ Q) (x : Outcome (canon κ Q)) :
    cst (canon κ Q) x = gen κ Q (cstF (toT (canon κ Q) Q x)) := by
  have := canon_dp h
  have hO := outVars_canon h
  refine (isAction_plus _ _).ext' isAction_gen (ext fun w => ?_)
  rw [Mods_plus, ctx_canon, Mods_Cn, Mods_singleton, mem_inter_iff, mem_Mods_gen, mem_ofPred_eq]
  simp only [mem_Mods, forall_mem_range, sat_lit, sat_cstF, toT, Finset.mem_filter]
  refine and_congr_right fun _ => ⟨fun H p hp => ?_, fun H q => ?_⟩
  · have hp' : p ∈ outVars (canon κ Q) := by rw [hO]; exact hp
    have := H ⟨p, hp'⟩
    rw [this]
    exact ⟨fun h => ⟨hp, hp', h⟩, fun ⟨_, _, h⟩ => h⟩
  · have hq : q.1 ∈ Q := (Set.ext_iff.1 hO q.1).1 q.2
    exact Bool.eq_iff_iff.2 ((H q.1 hq).trans ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hq, q.2, h⟩⟩)

theorem cst_outOf (h : Good κ Q) {T : Finset P} (hT : T ⊆ Q) :
    cst (canon κ Q) (outOf _ T) = gen κ Q (cstF T) := by
  rw [cst_canon h, toT_outOf h hT]

end canonOut

/-! ### Lemma `local` -/

section localLemma
variable {κ ψ : Fml P} {Q : Finset P} {V : Set P} {u : Finset P → ℝ} {p : Fml P → ℝ}

theorem RepOn.nc (h : RepOn pref κ Q V u p) : ∃ T ∈ Q.powerset, ∃ T' ∈ Q.powerset, u T ≠ u T' := h.1
theorem RepOn.prob (h : RepOn pref κ Q V u p) : KProb κ V p := h.2.1
theorem RepOn.fine (h : RepOn pref κ Q V u p) : KFine κ V p := h.2.2.1
theorem RepOn.rep (h : RepOn pref κ Q V u p) {σ σ' : P → Fml P} (hσ : Adm V Q σ) (hσ' : Adm V Q σ') :
    pref (canon κ Q) (gen κ Q σ) (gen κ Q σ') ↔ Val Q u p σ' ≤ Val Q u p σ := h.2.2.2 σ σ' hσ hσ'

theorem RepOn.exists_lt (h : RepOn pref κ Q V u p) : ∃ T ∈ Q.powerset, ∃ T' ∈ Q.powerset, u T' < u T := by
  obtain ⟨T, hT, T', hT', hne⟩ := h.nc
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact ⟨T', hT', T, hT, hl⟩
  · exact ⟨T, hT, T', hT', hl⟩

theorem RepOn.pref_cst (h : RepOn pref κ Q V u p) {T T' : Finset P} (hT : T ⊆ Q) (hT' : T' ⊆ Q) :
    pref (canon κ Q) (gen κ Q (cstF T)) (gen κ Q (cstF T')) ↔ u T' ≤ u T := by
  rw [h.rep adm_cstF adm_cstF, h.prob.val_cstF u hT, h.prob.val_cstF u hT']

theorem RepOn.nontrivial (h : RepOn pref κ Q V u p) : NonTrivial pref (canon κ Q) := by
  obtain ⟨T, hT, T', hT', hlt⟩ := h.exists_lt
  rw [Finset.mem_powerset] at hT hT'
  exact ⟨_, gen_mem_canon adm_cstF, _, gen_mem_canon adm_cstF,
    (h.pref_cst hT hT').2 hlt.le, fun h' => absurd ((h.pref_cst hT' hT).1 h') (not_le.2 hlt)⟩

/-- Lemma `local`: in a canonical representation, an event of `L(P \ Q)` is null iff it has
probability zero. -/
theorem IsRep.isNull_iff (hrep : IsRep pref κ Q u p) (hψ : InL (↑Q)ᶜ ψ) :
    IsNull pref (canon κ Q) ψ ↔ p ψ = 0 := by
  have hp := hrep.prob
  constructor
  · intro hnull
    by_contra hne
    have hpos : 0 < p ψ := lt_of_le_of_ne (hp.nonneg ψ hψ) (Ne.symm hne)
    obtain ⟨T, hT, T', hT', hlt⟩ := hrep.exists_lt
    rw [Finset.mem_powerset] at hT hT'
    have := (hnull _ (gen_mem_canon (κ := κ) (σ := cstF T) adm_cstF) _
      (gen_mem_canon (κ := κ) (σ := cstF T') adm_cstF) _
      (gen_mem_canon (κ := κ) (σ := cstF T') adm_cstF)).2
    rw [cond_gen, cond_gen, hrep.rep (adm_mixF hψ adm_cstF adm_cstF) (adm_mixF hψ adm_cstF adm_cstF),
      hp.val_mixF_cstF u hψ adm_cstF hT, hp.val_mixF_cstF u hψ adm_cstF hT'] at this
    have := mul_lt_mul_of_pos_right hlt hpos
    linarith
  · intro h0
    rintro _ ⟨σ, hσ, rfl⟩ _ ⟨σ', hσ', rfl⟩ _ ⟨δ, hδ, rfl⟩
    rw [cond_gen, cond_gen]
    have hz : ∀ τ : P → Fml P, Adm (↑Q)ᶜ Q τ → ∀ T, p (ψ ⋏ evt Q τ T) = 0 := fun τ hτ T => by
      have h1 : p (ψ ⋏ evt Q τ T) ≤ p ψ :=
        hp.mono (inL_conj.2 ⟨hψ, inL_evt hτ⟩) hψ fun w _ hw => (sat_conj.1 hw).1
      have h2 := hp.nonneg _ (inL_conj.2 ⟨hψ, inL_evt (T := T) hτ⟩)
      linarith
    have hv : ∀ τ, Adm (↑Q)ᶜ Q τ →
        Val Q u p (mixF ψ τ δ) = ∑ T ∈ Q.powerset, u T * p (∼ψ ⋏ evt Q δ T) := fun τ hτ => by
      rw [hp.val_mixF u hψ hτ hδ]; simp [hz τ hτ]
    refine ⟨(hrep.rep (adm_mixF hψ hσ hδ) (adm_mixF hψ hσ' hδ)).2 ?_,
      (hrep.rep (adm_mixF hψ hσ' hδ) (adm_mixF hψ hσ hδ)).2 ?_⟩ <;> rw [hv _ hσ, hv _ hσ']

/-- Kopylov's axioms hold for the preference transported from a non-trivial `𝒜(κ, Q)`. -/
theorem kaxioms (hA : SEUAxioms pref) (h : Good κ Q) (hnt : NonTrivial pref (canon κ Q)) :
    Kopylov.Axioms (KR κ (↑Q)ᶜ) (kpref pref κ Q (↑Q)ᶜ) := by
  have := canon_InD h
  have hR : Kopylov.IsAlgebra (KR κ (↑Q)ᶜ) := isAlgebra_KR
  have mem : ∀ {σ}, Adm (↑Q)ᶜ Q σ → gen κ Q σ ∈ canon κ Q := gen_mem_canon
  have hcst : ∀ T : KX Q, cst (canon κ Q) (outOf (canon κ Q) T.1) = gen κ Q (cstF T.1) :=
    fun T => cst_outOf h (Finset.mem_powerset.1 T.2)
  have htot : ∀ f g, Kopylov.IsAct (KR κ (↑Q)ᶜ) f → Kopylov.IsAct (KR κ (↑Q)ᶜ) g →
      kpref pref κ Q (↑Q)ᶜ f g ∨ kpref pref κ Q (↑Q)ᶜ g f := by
    intro f g hf hg
    obtain ⟨σ, hσ, rfl⟩ := exists_gact hf
    obtain ⟨σ', hσ', rfl⟩ := exists_gact hg
    rw [kpref_eq rfl rfl hσ hσ', kpref_eq rfl rfl hσ' hσ]
    exact (hA.order _).1 _ (mem hσ) _ (mem hσ')
  have htrans : ∀ f g k, Kopylov.IsAct (KR κ (↑Q)ᶜ) f → Kopylov.IsAct (KR κ (↑Q)ᶜ) g →
      Kopylov.IsAct (KR κ (↑Q)ᶜ) k → kpref pref κ Q (↑Q)ᶜ f g → kpref pref κ Q (↑Q)ᶜ g k →
      kpref pref κ Q (↑Q)ᶜ f k := by
    intro f g k hf hg hk
    obtain ⟨σ, hσ, rfl⟩ := exists_gact hf
    obtain ⟨σ', hσ', rfl⟩ := exists_gact hg
    obtain ⟨σ'', hσ'', rfl⟩ := exists_gact hk
    rw [kpref_eq rfl rfl hσ hσ', kpref_eq rfl rfl hσ' hσ'', kpref_eq rfl rfl hσ hσ'']
    exact (hA.order _).2 _ (mem hσ) _ (mem hσ') _ (mem hσ'')
  have hmono : ∀ E ∈ KR κ (↑Q)ᶜ,
      (∀ x y : KX Q, ∀ k, Kopylov.IsAct (KR κ (↑Q)ᶜ) k →
        (kpref pref κ Q (↑Q)ᶜ (fun _ => x) (fun _ => y) ↔
          kpref pref κ Q (↑Q)ᶜ (Kopylov.mix (fun _ => x) E k) (Kopylov.mix (fun _ => y) E k))) ∨
      (∀ x y : KX Q, ∀ k, Kopylov.IsAct (KR κ (↑Q)ᶜ) k →
        kpref pref κ Q (↑Q)ᶜ (Kopylov.mix (fun _ => x) E k) (Kopylov.mix (fun _ => y) E k)) := by
    rintro _ ⟨ψ, hψ, rfl⟩
    by_cases hnull : IsNull pref (canon κ Q) ψ
    · right
      intro x y k hk
      obtain ⟨ρ, hρ, rfl⟩ := exists_gact hk
      rw [kpref_eq (mix_eq (const_gact x) rfl) (mix_eq (const_gact y) rfl) (adm_mixF hψ adm_cstF hρ)
        (adm_mixF hψ adm_cstF hρ), ← cond_gen, ← cond_gen]
      exact (hnull _ (mem adm_cstF) _ (mem adm_cstF) _ (mem hρ)).1
    · left
      intro x y k hk
      obtain ⟨ρ, hρ, rfl⟩ := exists_gact hk
      rw [kpref_eq (mix_eq (const_gact x) rfl) (mix_eq (const_gact y) rfl) (adm_mixF hψ adm_cstF hρ)
        (adm_mixF hψ adm_cstF hρ), ← cond_gen, ← cond_gen,
        kpref_eq (const_gact x) (const_gact y) adm_cstF adm_cstF, ← hcst x, ← hcst y]
      exact (hA.mono _ ψ (inL_mem_events hψ) hnull _ _ _ (mem hρ)).symm
  have hstr : ∀ a b : KX Q, Kopylov.Strict (kpref pref κ Q (↑Q)ᶜ) (fun _ => a) (fun _ => b) ↔
      Strict pref (canon κ Q) (cst (canon κ Q) (outOf _ a.1)) (cst (canon κ Q) (outOf _ b.1)) := by
    intro a b
    unfold Kopylov.Strict Strict
    rw [kpref_eq (const_gact a) (const_gact b) adm_cstF adm_cstF,
      kpref_eq (const_gact b) (const_gact a) adm_cstF adm_cstF, hcst, hcst]
  refine ⟨htot, htrans, ?_, hmono, ?_, ?_, ?_⟩
  · -- P2(R)
    rintro _ ⟨ψ, hψ, rfl⟩ f g hf hg x y
    obtain ⟨σ, hσ, rfl⟩ := exists_gact hf
    obtain ⟨σ', hσ', rfl⟩ := exists_gact hg
    rw [kpref_eq (mix_eq rfl (const_gact x)) (mix_eq rfl (const_gact x)) (adm_mixF hψ hσ adm_cstF)
        (adm_mixF hψ hσ' adm_cstF),
      kpref_eq (mix_eq rfl (const_gact y)) (mix_eq rfl (const_gact y)) (adm_mixF hψ hσ adm_cstF)
        (adm_mixF hψ hσ' adm_cstF), ← cond_gen, ← cond_gen, ← cond_gen, ← cond_gen]
    exact (stp hA (inL_mem_events hψ) (mem hσ) (mem hσ') (mem adm_cstF) (mem adm_cstF)).1
  · -- P4(R)
    rintro _ ⟨ψ, hψ, rfl⟩ _ ⟨φ, hφ, rfl⟩ x x' z z' hx hz hxz
    rw [kpref_eq (mix_eq (const_gact x) (const_gact x')) (mix_eq (const_gact x) (const_gact x'))
      (adm_mixF hψ adm_cstF adm_cstF) (adm_mixF hφ adm_cstF adm_cstF), ← cond_gen, ← cond_gen,
      ← hcst x, ← hcst x'] at hxz
    rw [kpref_eq (mix_eq (const_gact z) (const_gact z')) (mix_eq (const_gact z) (const_gact z'))
      (adm_mixF hψ adm_cstF adm_cstF) (adm_mixF hφ adm_cstF adm_cstF), ← cond_gen, ← cond_gen,
      ← hcst z, ← hcst z']
    exact (hA.lik _ ψ (inL_mem_events hψ) φ (inL_mem_events hφ) _ _ _ _ ((hstr x x').1 hx)
      ((hstr z z').1 hz)).1 hxz
  · -- P5(R)
    obtain ⟨_, ⟨σ, hσ, rfl⟩, _, ⟨σ', hσ', rfl⟩, hst⟩ := hnt
    refine Kopylov.nontrivial_of hR htot htrans hmono (isAct_gact hσ) (isAct_gact hσ') ?_
    unfold Kopylov.Strict; rw [kpref_eq rfl rfl hσ hσ', kpref_eq rfl rfl hσ' hσ]; exact hst
  · -- P6(R)
    intro x f g hf hg hfg
    obtain ⟨σ, hσ, rfl⟩ := exists_gact hf
    obtain ⟨σ', hσ', rfl⟩ := exists_gact hg
    have hst : Strict pref (canon κ Q) (gen κ Q σ) (gen κ Q σ') := by
      unfold Kopylov.Strict at hfg; rwa [kpref_eq rfl rfl hσ hσ', kpref_eq rfl rfl hσ' hσ] at hfg
    obtain ⟨n, s, ⟨hsE, hsC, hsD⟩, hs⟩ := hA.fine _ _ (mem hσ) _ (mem hσ') hst (outOf _ x.1)
    let w₀ : World P := fun _ => false
    let ψ : Fin n → Fml P := fun i => substV (↑Q) w₀ (s i)
    have hψL : ∀ i, InL (↑Q)ᶜ (ψ i) := fun i => inL_substV_compl
    have hψeq : ∀ i, ∀ w, Sat w κ → (Sat w (ψ i) ↔ Sat w (s i)) := fun i w hw =>
      sat_substV_of_events h.inL (hsE i) hw w₀
    have hctx : ctx (canon κ Q) = Cn {κ} := ctx_canon
    refine ⟨n, fun i => sem κ (ψ i), ⟨fun i => ⟨ψ i, hψL i, rfl⟩, fun i j hij => ?_, fun w => ?_⟩,
      fun i => ?_⟩
    · refine Set.disjoint_left.2 fun w h₁ h₂ => ?_
      have h' := hsD i j hij; rw [hctx] at h'
      have h'' := mem_Cn.1 h' w.1 (by simp)
      simp only [sat_neg, sat_conj] at h''
      exact h'' ⟨(hψeq i w.1 w.2).1 h₁, (hψeq j w.1 w.2).1 h₂⟩
    · rw [hctx] at hsC
      obtain ⟨i, -, hi⟩ := sat_bigDisj.1 (mem_Cn.1 hsC w.1 (by simp))
      exact ⟨i, (hψeq i w.1 w.2).2 hi⟩
    · have hcond : ∀ B ∈ canon κ Q,
          cst (canon κ Q) (outOf _ x.1) ◃s i▹ B = gen κ Q (cstF x.1) ◃ψ i▹ B := fun B hB => by
        rw [hcst x]
        exact cond_congr (mem adm_cstF) hB (by
          rw [hctx]; exact mem_Cn.2 fun w hw => sat_iff.2 (hψeq i w (by simpa using hw)).symm)
      obtain ⟨h₁, h₂⟩ := hs i
      rw [hcond _ (mem hσ), cond_gen] at h₁
      rw [hcond _ (mem hσ'), cond_gen] at h₂
      unfold Kopylov.Strict
      rw [kpref_eq (mix_eq (const_gact x) rfl) rfl (adm_mixF (hψL i) adm_cstF hσ) hσ',
        kpref_eq rfl (mix_eq (const_gact x) rfl) hσ' (adm_mixF (hψL i) adm_cstF hσ),
        kpref_eq rfl (mix_eq (const_gact x) rfl) hσ (adm_mixF (hψL i) adm_cstF hσ'),
        kpref_eq (mix_eq (const_gact x) rfl) rfl (adm_mixF (hψL i) adm_cstF hσ') hσ]
      exact ⟨h₁, h₂⟩

/-- **Lemma `local`** (existence), for `𝒜(κ, Q)`. -/
theorem exists_isRep (hK : Kopylov.Theorem31.{u, u}) (hA : SEUAxioms pref) (h : Good κ Q)
    (hnt : NonTrivial pref (canon κ Q)) : ∃ u p, IsRep pref κ Q u p := by
  obtain ⟨u', p', hnc, hpr, hfine, hrep⟩ :=
    (hK (KS κ) (KX Q) (KR κ (↑Q)ᶜ) (kpref pref κ Q (↑Q)ᶜ) isAlgebra_KR).1.1 (kaxioms hA h hnt)
  exact ⟨_, _, RepOn.ofK hnc hpr hfine hrep⟩

end localLemma


/-! ### More on `κ`-probabilities and canonical representations -/

section more
variable {κ θ φ ψ : Fml P} {V V' : Set P} {p : Fml P → ℝ} {Q R : Finset P} {σ ρ : P → Fml P}
  {u : Finset P → ℝ}

theorem Adm.mono (h : Adm V Q σ) (hV : V ⊆ V') : Adm V' Q σ := fun q hq => (h q hq).mono hV

theorem adm_merge (hσ : Adm V Q σ) (hρ : Adm V R ρ) : Adm V (Q ∪ R) (merge Q σ ρ) := fun q hq => by
  unfold merge; split_ifs with h
  · exact hσ q h
  · exact hρ q ((Finset.mem_union.1 hq).resolve_left h)

theorem KProb.mono_set (hp : KProb κ V p) (h : V' ⊆ V) : KProb κ V' p where
  nonneg φ hφ := hp.nonneg φ (hφ.mono h)
  top := hp.top
  congr φ ψ hφ hψ := hp.congr φ ψ (hφ.mono h) (hψ.mono h)
  add φ ψ hφ hψ := hp.add φ ψ (hφ.mono h) (hψ.mono h)

theorem KProb.congr_kappa (hp : KProb κ V p) {κ' : Fml P} (h : ∀ w, Sat w κ ↔ Sat w κ') :
    KProb κ' V p where
  nonneg := hp.nonneg
  top := hp.top
  congr φ ψ hφ hψ h' := hp.congr φ ψ hφ hψ fun w hw => h' w ((h w).1 hw)
  add φ ψ hφ hψ h' := hp.add φ ψ hφ hψ fun w hw => h' w ((h w).1 hw)

theorem KFine.congr_kappa (hf : KFine κ V p) {κ' : Fml P} (h : ∀ w, Sat w κ ↔ Sat w κ') :
    KFine κ' V p := by
  intro ε hε
  obtain ⟨n, φ, hφV, ⟨hc, hd⟩, hφε⟩ := hf ε hε
  exact ⟨n, φ, hφV, ⟨fun w hw => hc w ((h w).2 hw), fun i j hij w hw => hd i j hij w ((h w).2 hw)⟩, hφε⟩

theorem RepOn.congr_kappa (hr : RepOn pref κ Q V u p) {κ' : Fml P} (h : ∀ w, Sat w κ ↔ Sat w κ') :
    RepOn pref κ' Q V u p := by
  obtain ⟨hnc, hp, hf, hrep⟩ := hr
  refine ⟨hnc, hp.congr_kappa h, hf.congr_kappa h, fun σ σ' hσ hσ' => ?_⟩
  rw [← canon_congr_kappa h, ← gen_congr_kappa h, ← gen_congr_kappa h]; exact hrep σ σ' hσ hσ'

theorem KProb.comm (hp : KProb κ V p) (hφ : InL V φ) (hψ : InL V ψ) : p (φ ⋏ ψ) = p (ψ ⋏ φ) :=
  hp.congr' (inL_conj.2 ⟨hφ, hψ⟩) (inL_conj.2 ⟨hψ, hφ⟩) fun w _ => by simp [and_comm]

theorem KProb.conj_le (hp : KProb κ V p) (hφ : InL V φ) (hψ : InL V ψ) : p (φ ⋏ ψ) ≤ p φ :=
  hp.mono (inL_conj.2 ⟨hφ, hψ⟩) hφ fun _ _ h => (sat_conj.1 h).1

/-- The sum of a `κ`-probability over a `κ`-partition is `1`. -/
theorem KProb.sum_part (hp : KProb κ V p) {n : ℕ} {φ : Fin n → Fml P} (hφ : ∀ i, InL V (φ i))
    (hpart : KPart κ φ) : ∑ i, p (φ i) = 1 := by
  rw [← hp.top]
  exact (hp.sum_eq (fun i _ => hφ i) (fun i _ j _ hij w hw => hpart.2 i j hij w hw) inL_top
    fun w hw => ⟨fun _ => by obtain ⟨i, hi⟩ := hpart.1 w hw; exact ⟨i, Finset.mem_univ _, hi⟩,
      fun _ => trivial⟩).symm

/-- A finely ranged `κ`-probability gives some formula a probability strictly between `0` and `1`. -/
theorem KProb.exists_mid (hp : KProb κ V p) (hf : KFine κ V p) :
    ∃ θ, InL V θ ∧ 0 < p θ ∧ p θ < 1 := by
  obtain ⟨n, φ, hφV, hpart, hφε⟩ := hf (1 / 2) (by norm_num)
  have hsum := hp.sum_part hφV hpart
  by_contra hcon
  push Not at hcon
  have : ∀ i, p (φ i) = 0 := fun i => by
    have h0 := hp.nonneg _ (hφV i)
    by_contra hne
    have := hcon (φ i) (hφV i) (lt_of_le_of_ne h0 (Ne.symm hne))
    linarith [hφε i]
  simp [this] at hsum

theorem sat_evt_merge (hQR : Disjoint Q R) {T S : Finset P} (hT : T ⊆ Q) (hS : S ⊆ R) {w : World P} :
    Sat w (evt (Q ∪ R) (merge Q σ ρ) (T ∪ S)) ↔ Sat w (evt Q σ T) ∧ Sat w (evt R ρ S) := by
  have hSQ : ∀ q ∈ Q, q ∉ S := fun q hq hs => Finset.disjoint_left.1 hQR hq (hS hs)
  have hTR : ∀ r ∈ R, r ∉ T := fun r hr ht => Finset.disjoint_left.1 hQR (hT ht) hr
  simp only [sat_evt, Finset.mem_union, merge]
  constructor
  · intro h
    refine ⟨fun q hq => ?_, fun r hr => ?_⟩
    · have := h q (.inl hq); simp only [hq, ite_true] at this
      rw [this]; exact ⟨fun h' => h'.resolve_right (hSQ q hq), .inl⟩
    · have hrQ : r ∉ Q := fun h' => Finset.disjoint_left.1 hQR h' hr
      have := h r (.inr hr); simp only [hrQ, ite_false] at this
      rw [this]; exact ⟨fun h' => h'.resolve_left (hTR r hr), .inr⟩
  · rintro ⟨h₁, h₂⟩ q hq
    by_cases hqQ : q ∈ Q
    · simp only [hqQ, ite_true]; rw [h₁ q hqQ]
      exact ⟨.inl, fun h' => h'.resolve_right (hSQ q hqQ)⟩
    · simp only [hqQ, ite_false]
      have hqR := hq.resolve_left hqQ
      rw [h₂ q hqR]
      exact ⟨.inr, fun h' => h'.resolve_left (hTR q hqR)⟩

theorem KProb.val_merge (hp : KProb κ V p) (hQR : Disjoint Q R) (u : Finset P → ℝ) (hσ : Adm V Q σ)
    (hρ : Adm V R ρ) : Val (Q ∪ R) u p (merge Q σ ρ) =
      ∑ T ∈ Q.powerset, ∑ S ∈ R.powerset, u (T ∪ S) * p (evt Q σ T ⋏ evt R ρ S) := by
  rw [← Finset.sum_product' (f := fun T S => u (T ∪ S) * p (evt Q σ T ⋏ evt R ρ S))]
  unfold Val
  symm
  refine Finset.sum_bij' (fun x _ => x.1 ∪ x.2) (fun U _ => (U ∩ Q, U ∩ R)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T, S⟩ hx
    simp only [Finset.mem_product, Finset.mem_powerset] at hx ⊢
    exact Finset.union_subset_union hx.1 hx.2
  · intro U hU
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · rintro ⟨T, S⟩ hx
    simp only [Finset.mem_product, Finset.mem_powerset] at hx
    obtain ⟨hT, hS⟩ := hx
    ext a
    · simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨ha | ha, hq⟩
        · exact ha
        · exact absurd (hS ha) (Finset.disjoint_left.1 hQR hq)
      · intro ha; exact ⟨.inl ha, hT ha⟩
    · simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨ha | ha, hr⟩
        · exact absurd hr (Finset.disjoint_left.1 hQR (hT ha))
        · exact ha
      · intro ha; exact ⟨.inr ha, hS ha⟩
  · intro U hU
    rw [Finset.mem_powerset] at hU
    ext a; simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨ha, -⟩ | ⟨ha, -⟩) <;> exact ha
    · intro ha; rcases Finset.mem_union.1 (hU ha) with h | h
      · exact .inl ⟨ha, h⟩
      · exact .inr ⟨ha, h⟩
  · rintro ⟨T, S⟩ hx
    simp only [Finset.mem_product, Finset.mem_powerset] at hx
    have h1 : InL V (evt Q σ T ⋏ evt R ρ S) := inL_conj.2 ⟨inL_evt hσ, inL_evt hρ⟩
    rw [hp.congr' h1 (inL_evt (adm_merge hσ hρ)) fun w _ => by
      rw [sat_evt_merge hQR hx.1 hx.2, sat_conj]]

theorem KProb.val_merge_cstF (hp : KProb κ V p) (hQR : Disjoint Q R) (hσ : Adm V Q σ) {S : Finset P}
    (hS : S ⊆ R) : Val (Q ∪ R) u p (merge Q σ (cstF S)) = Val Q (fun T => u (T ∪ S)) p σ := by
  rw [hp.val_merge hQR u hσ adm_cstF]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_eq_single S]
  · rw [hp.evt_cstF (inL_evt hσ) hS hS, ite_eq_left rfl]
  · intro S' hS' hne
    rw [hp.evt_cstF (inL_evt hσ) (Finset.mem_powerset.1 hS') hS, ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_powerset.2 hS) h

theorem KProb.val_merge_mix (hp : KProb κ V p) (hQR : Disjoint Q R) (hσ : Adm V Q σ) (hθ : InL V θ)
    {S₁ S₂ : Finset P} (hS₁ : S₁ ⊆ R) (hS₂ : S₂ ⊆ R) :
    Val (Q ∪ R) u p (merge Q σ (mixF θ (cstF S₁) (cstF S₂))) =
      ∑ T ∈ Q.powerset, (u (T ∪ S₁) * p (evt Q σ T ⋏ θ) + u (T ∪ S₂) * p (evt Q σ T ⋏ ∼θ)) := by
  rw [hp.val_merge hQR u hσ (adm_mixF hθ adm_cstF adm_cstF)]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hev : InL V (evt Q σ T) := inL_evt hσ
  have hc : ∀ S S' : Finset P, InL V (evt R (cstF S') S) := fun _ _ => inL_evt adm_cstF
  have split : ∀ S, p (evt Q σ T ⋏ evt R (mixF θ (cstF S₁) (cstF S₂)) S) =
      p ((evt Q σ T ⋏ θ) ⋏ evt R (cstF S₁) S) + p ((evt Q σ T ⋏ ∼θ) ⋏ evt R (cstF S₂) S) := by
    intro S
    rw [← hp.add _ _ (by simp [hev, hθ, hc]) (by simp [hev, hθ, hc])
      (fun w _ h => by simp only [sat_conj, sat_neg] at h; exact h.2.1.2 h.1.1.2)]
    refine hp.congr' (by simp [hev, inL_evt (adm_mixF hθ (adm_cstF (V := V) (Q := R) (T := S₁)) adm_cstF)])
      (by simp [hev, hθ, hc]) fun w _ => ?_
    rw [sat_conj, sat_evt_mixF]; simp only [sat_disj, sat_conj, sat_neg]; tauto
  have h1 : ∑ S ∈ R.powerset, u (T ∪ S) * p ((evt Q σ T ⋏ θ) ⋏ evt R (cstF S₁) S) =
      u (T ∪ S₁) * p (evt Q σ T ⋏ θ) := by
    rw [Finset.sum_eq_single S₁]
    · rw [hp.evt_cstF (inL_conj.2 ⟨hev, hθ⟩) hS₁ hS₁, ite_eq_left rfl]
    · intro S hS hne
      rw [hp.evt_cstF (inL_conj.2 ⟨hev, hθ⟩) (Finset.mem_powerset.1 hS) hS₁, ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_powerset.2 hS₁) h
  have h2 : ∑ S ∈ R.powerset, u (T ∪ S) * p ((evt Q σ T ⋏ ∼θ) ⋏ evt R (cstF S₂) S) =
      u (T ∪ S₂) * p (evt Q σ T ⋏ ∼θ) := by
    rw [Finset.sum_eq_single S₂]
    · rw [hp.evt_cstF (inL_conj.2 ⟨hev, inL_neg.2 hθ⟩) hS₂ hS₂, ite_eq_left rfl]
    · intro S hS hne
      rw [hp.evt_cstF (inL_conj.2 ⟨hev, inL_neg.2 hθ⟩) (Finset.mem_powerset.1 hS) hS₂, ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_powerset.2 hS₂) h
  rw [Finset.sum_congr rfl fun S _ => by rw [split S, mul_add], Finset.sum_add_distrib, h1, h2]

end more

/-! ### Lemma `update` -/

section update
variable {κ θ : Fml P} {Q : Finset P} {u : Finset P → ℝ} {p : Fml P → ℝ}

theorem IsRep.prob_pos (hA : SEUAxioms pref) (h : Good κ Q) (hrep : IsRep pref κ Q u p)
    (hθ : InL (↑Q)ᶜ θ) (hc : ∃ w, Sat w (κ ⋏ θ)) : 0 < p θ := by
  have := canon_InD h
  have hθc : ∼θ ∉ ctx (canon κ Q) := by
    rw [ctx_canon]; intro hn
    obtain ⟨w, hw⟩ := hc
    exact (sat_neg.1 (mem_Cn.1 hn w (by simpa using (sat_conj.1 hw).1))) (sat_conj.1 hw).2
  have hnn := hA.full _ hrep.nontrivial θ (inL_mem_events hθ) hθc
  rw [hrep.isNull_iff hθ] at hnn
  exact lt_of_le_of_ne (hrep.prob.nonneg θ hθ) (Ne.symm hnn)

/-- **Lemma `update`**: learning `θ ∈ L(P \ Q)` conditions the probability. -/
theorem IsRep.update (hA : SEUAxioms pref) (h : Good κ Q) (hrep : IsRep pref κ Q u p)
    (hθ : InL (↑Q)ᶜ θ) (hc : ∃ w, Sat w (κ ⋏ θ)) :
    IsRep pref (κ ⋏ θ) Q u (fun ρ => p (ρ ⋏ θ) / p θ) := by
  have := canon_InD h
  have hp := hrep.prob
  have hθev : θ ∈ events (canon κ Q) := inL_mem_events hθ
  have hθc : ∼θ ∉ ctx (canon κ Q) := by
    rw [ctx_canon]; intro hn
    obtain ⟨w, hw⟩ := hc
    exact (sat_neg.1 (mem_Cn.1 hn w (by simpa using (sat_conj.1 hw).1))) (sat_conj.1 hw).2
  have hθpos := hrep.prob_pos hA h hθ hc
  have hp' : KProb (κ ⋏ θ) (↑Q)ᶜ (fun ρ => p (ρ ⋏ θ) / p θ) :=
    { nonneg := fun φ hφ => div_nonneg (hp.nonneg _ (inL_conj.2 ⟨hφ, hθ⟩)) hθpos.le
      top := by
        rw [hp.congr' (inL_conj.2 ⟨inL_top, hθ⟩) hθ fun w _ => by simp, div_self hθpos.ne']
      congr := fun φ ψ hφ hψ h' => by
        rw [hp.congr' (inL_conj.2 ⟨hφ, hθ⟩) (inL_conj.2 ⟨hψ, hθ⟩) fun w hw => by
          simp only [sat_conj]; constructor
          · rintro ⟨h1, h2⟩; exact ⟨(h' w (sat_conj.2 ⟨hw, h2⟩)).1 h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨(h' w (sat_conj.2 ⟨hw, h2⟩)).2 h1, h2⟩]
      add := fun φ ψ hφ hψ h' => by
        rw [← add_div, ← hp.add _ _ (inL_conj.2 ⟨hφ, hθ⟩) (inL_conj.2 ⟨hψ, hθ⟩) fun w hw ⟨h1, h2⟩ =>
          h' w (sat_conj.2 ⟨hw, (sat_conj.1 h1).2⟩) ⟨(sat_conj.1 h1).1, (sat_conj.1 h2).1⟩]
        congr 1
        exact hp.congr' (inL_conj.2 ⟨inL_disj.2 ⟨hφ, hψ⟩, hθ⟩)
          (inL_disj.2 ⟨inL_conj.2 ⟨hφ, hθ⟩, inL_conj.2 ⟨hψ, hθ⟩⟩) fun w _ => by simp; tauto }
  have hf' : KFine (κ ⋏ θ) (↑Q)ᶜ (fun ρ => p (ρ ⋏ θ) / p θ) := by
    intro ε hε
    obtain ⟨n, φ, hφV, ⟨hc', hd'⟩, hφε⟩ := hrep.fine (ε * p θ) (mul_pos hε hθpos)
    refine ⟨n, φ, hφV, ⟨fun w hw => hc' w (sat_conj.1 hw).1,
      fun i j hij w hw => hd' i j hij w (sat_conj.1 hw).1⟩, fun i => ?_⟩
    change p (φ i ⋏ θ) / p θ < ε
    rw [div_lt_iff₀ hθpos]
    exact lt_of_le_of_lt (hp.conj_le (hφV i) hθ) (hφε i)
  have hval : ∀ σ, Adm (↑Q)ᶜ Q σ → Val Q u (fun ρ => p (ρ ⋏ θ) / p θ) σ =
      (∑ T ∈ Q.powerset, u T * p (θ ⋏ evt Q σ T)) / p θ := fun σ hσ => by
    unfold Val; rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    change u T * (p (evt Q σ T ⋏ θ) / p θ) = _
    rw [hp.comm (inL_evt hσ) hθ, div_eq_mul_inv, mul_assoc]
  refine ⟨hrep.nc, hp', hf', fun σ σ' hσ hσ' => ?_⟩
  have hD : gen κ Q (cstF ∅) ∈ canon κ Q := gen_mem_canon adm_cstF
  rw [← learn_canon (κ := κ) hθ (fun w _ => Iff.rfl), ← gen_plus (κ := κ) (σ := σ) (fun w _ => Iff.rfl),
    ← gen_plus (κ := κ) (σ := σ') (fun w _ => Iff.rfl),
    hA.update _ θ hθev hθc _ (gen_mem_canon hσ) _ (gen_mem_canon hσ') _ hD, cond_gen, cond_gen,
    hrep.rep (adm_mixF hθ hσ adm_cstF) (adm_mixF hθ hσ' adm_cstF),
    hp.val_mixF u hθ hσ adm_cstF, hp.val_mixF u hθ hσ' adm_cstF, hval σ hσ, hval σ' hσ',
    div_le_div_iff_of_pos_right hθpos, add_le_add_iff_right]

end update


/-! ### Lemma `sep` -/

section sep
variable {κ : Fml P} {Q R : Finset P}

theorem Good.mono {Q' : Finset P} (h : Good κ Q) (hQ'ne : Q'.Nonempty) (hsub : Q' ⊆ Q) : Good κ Q' :=
  ⟨hQ'ne, h.inL.mono (compl_subset_compl.2 (Finset.coe_subset.2 hsub)), h.cons⟩

theorem compl_union_subset_left : (↑(Q ∪ R) : Set P)ᶜ ⊆ (↑Q)ᶜ :=
  compl_subset_compl.2 (by simp)

theorem compl_union_subset_right : (↑(Q ∪ R) : Set P)ᶜ ⊆ (↑R)ᶜ :=
  compl_subset_compl.2 (by simp)

/-- P7 for canonical problems: `⟨κ, σ⟩ + ⟨κ, ρ⟩ = ⟨κ, (σ, ρ)⟩`. -/
theorem sep_apply (hA : SEUAxioms pref) (hQR : Disjoint Q R) (hg : Good κ (Q ∪ R)) (hQne : Q.Nonempty)
    (hRne : R.Nonempty) {σ σ' ρ : P → Fml P} (hσ : Adm (↑(Q ∪ R))ᶜ Q σ) (hσ' : Adm (↑(Q ∪ R))ᶜ Q σ')
    (hρ : Adm (↑(Q ∪ R))ᶜ R ρ) :
    pref (canon κ Q) (gen κ Q σ) (gen κ Q σ') ↔
      pref (canon κ (Q ∪ R)) (gen κ (Q ∪ R) (merge Q σ ρ)) (gen κ (Q ∪ R) (merge Q σ' ρ)) := by
  have hgQ := hg.mono hQne Finset.subset_union_left
  have hgR := hg.mono hRne Finset.subset_union_right
  have i₁ := canon_InD hgQ
  have i₂ := canon_InD hgR
  have i₃ := canon_InD hg
  have hsubQ := compl_union_subset_left (Q := Q) (R := R)
  have hsubR := compl_union_subset_right (Q := Q) (R := R)
  rw [← gen_add_gen hQR, ← gen_add_gen hQR]
  refine hA.sep (canon κ Q) (canon κ R) (canon κ (Q ∪ R)) (by rw [ctx_canon, ctx_canon])
    (by rw [ctx_canon, ctx_canon])
    (by rw [outVars_canon hgQ, outVars_canon hgR]; exact Finset.disjoint_coe.2 hQR)
    (by rw [outVars_canon hgQ, outVars_canon hgR, outVars_canon hg, Finset.coe_union])
    _ (gen_mem_canon (hσ.mono hsubQ)) _ (gen_mem_canon (hσ'.mono hsubQ)) _
    (gen_mem_canon (hρ.mono hsubR)) ?_ ?_ ?_
  · rw [outVars_canon hgR]; exact axIn_gen hQR hgR.inL (hσ.mono hsubR)
  · rw [outVars_canon hgR]; exact axIn_gen hQR hgR.inL (hσ'.mono hsubR)
  · rw [outVars_canon hgQ]; exact axIn_gen hQR.symm hgQ.inL (hρ.mono hsubQ)

/-- Lemma `sep`: non-triviality passes to `𝒜(κ, Q ∪ R)`. -/
theorem nontrivial_union (hA : SEUAxioms pref) (hQR : Disjoint Q R) (hg : Good κ (Q ∪ R))
    (hQne : Q.Nonempty) (hRne : R.Nonempty) {u : Finset P → ℝ} {p : Fml P → ℝ}
    (hrep : IsRep pref κ Q u p) : NonTrivial pref (canon κ (Q ∪ R)) := by
  obtain ⟨T, hT, T', hT', hlt⟩ := hrep.exists_lt
  rw [Finset.mem_powerset] at hT hT'
  have e := fun {σ σ'} (hσ : Adm (↑(Q ∪ R))ᶜ Q σ) (hσ' : Adm (↑(Q ∪ R))ᶜ Q σ') =>
    sep_apply hA hQR hg hQne hRne (ρ := cstF ∅) hσ hσ' adm_cstF
  refine ⟨_, gen_mem_canon (adm_merge (adm_cstF (T := T)) adm_cstF), _,
    gen_mem_canon (adm_merge (adm_cstF (T := T')) adm_cstF),
    (e adm_cstF adm_cstF).1 ((hrep.pref_cst hT hT').2 hlt.le), fun h' => ?_⟩
  exact absurd ((hrep.pref_cst hT' hT).1 ((e adm_cstF adm_cstF).2 h')) (not_le.2 hlt)

/-- Lemma `sep` (b). -/
theorem sep_trivial (hA : SEUAxioms pref) (hQR : Disjoint Q R) (hg : Good κ (Q ∪ R))
    (hQne : Q.Nonempty) (hRne : R.Nonempty) (ht : ¬ NonTrivial pref (canon κ Q))
    {u' : Finset P → ℝ} {p' : Fml P → ℝ} (hrep : IsRep pref κ (Q ∪ R) u' p') {T T' S : Finset P}
    (hT : T ⊆ Q) (hT' : T' ⊆ Q) (hS : S ⊆ R) : u' (T ∪ S) = u' (T' ∪ S) := by
  have := canon_InD (hg.mono hQne Finset.subset_union_left)
  have hp' := hrep.prob
  have e : ∀ {A B : Finset P}, A ⊆ Q → B ⊆ Q → u' (B ∪ S) ≤ u' (A ∪ S) := fun {A B} hA' hB' => by
    have h1 := pref_of_trivial hA ht (gen_mem_canon (κ := κ) (adm_cstF (T := A)))
      (gen_mem_canon (κ := κ) (adm_cstF (T := B)))
    rw [sep_apply hA hQR hg hQne hRne (ρ := cstF S) adm_cstF adm_cstF adm_cstF,
      hrep.rep (adm_merge adm_cstF adm_cstF) (adm_merge adm_cstF adm_cstF),
      hp'.val_merge_cstF hQR adm_cstF hS, hp'.val_merge_cstF hQR adm_cstF hS,
      hp'.val_cstF _ hA', hp'.val_cstF _ hB'] at h1
    exact h1
  exact le_antisymm (e hT' hT) (e hT hT')

/-- **Lemma `sep`** (a). -/
theorem sep_nontrivial (hK : Kopylov.Theorem31.{u, u}) (hA : SEUAxioms pref) (hQR : Disjoint Q R)
    (hg : Good κ (Q ∪ R)) (hQne : Q.Nonempty) (hRne : R.Nonempty) {u u' : Finset P → ℝ}
    {p p' : Fml P → ℝ} (hrep : IsRep pref κ Q u p) (hrep' : IsRep pref κ (Q ∪ R) u' p') :
    (∀ φ, InL (↑(Q ∪ R))ᶜ φ → p' φ = p φ) ∧
      ∃ a : ℝ, 0 < a ∧ ∃ b : Finset P → ℝ, ∀ T ⊆ Q, ∀ S ⊆ R, u' (T ∪ S) = a * u T + b S := by
  set V : Set P := (↑(Q ∪ R))ᶜ with hVdef
  have hVQ : V ⊆ (↑Q)ᶜ := compl_union_subset_left
  have hp := hrep.prob
  have hp' := hrep'.prob
  have hpV : KProb κ V p := hp.mono_set hVQ
  have hfV : KFine κ V p := by
    have := hrep.fine.restrict (V := (↑Q)ᶜ) (R := R) (fun r hr hrQ => Finset.disjoint_left.1 hQR hrQ hr)
      (by rw [← compl_union_eq]; exact hg.inL) hp
    rwa [← compl_union_eq] at this
  have hr₀ : RepOn pref κ Q V u p :=
    ⟨hrep.nc, hpV, hfV, fun σ σ' hσ hσ' => hrep.rep (hσ.mono hVQ) (hσ'.mono hVQ)⟩
  -- for each `S ⊆ R`, `(T ↦ u' (T ∪ S), p')` represents `≿_{𝒜(κ, Q)}` on `L(V)^Q`
  have hrepS : ∀ S ⊆ R, ∀ σ σ', Adm V Q σ → Adm V Q σ' →
      (pref (canon κ Q) (gen κ Q σ) (gen κ Q σ') ↔
        Val Q (fun T => u' (T ∪ S)) p' σ' ≤ Val Q (fun T => u' (T ∪ S)) p' σ) := by
    intro S hS σ σ' hσ hσ'
    rw [sep_apply hA hQR hg hQne hRne hσ hσ' (adm_cstF (T := S)),
      hrep'.rep (adm_merge hσ adm_cstF) (adm_merge hσ' adm_cstF),
      hp'.val_merge_cstF hQR hσ hS, hp'.val_merge_cstF hQR hσ' hS]
  have hr₁ : ∀ S ⊆ R, RepOn pref κ Q V (fun T => u' (T ∪ S)) p' := by
    intro S hS
    refine ⟨?_, hp', hrep'.fine, hrepS S hS⟩
    obtain ⟨T, hT, T', hT', hlt⟩ := hr₀.exists_lt
    refine ⟨T, hT, T', hT', fun he => ?_⟩
    rw [Finset.mem_powerset] at hT hT'
    have h1 := (hr₀.pref_cst hT' hT).not.2 (not_le.2 hlt)
    rw [hrepS S hS _ _ adm_cstF adm_cstF, hp'.val_cstF _ hT, hp'.val_cstF _ hT'] at h1
    exact h1 (le_of_eq he)
  have hU : ∀ S : Finset P, ∃ a b : ℝ, S ⊆ R → 0 < a ∧ ∀ T ∈ Q.powerset, u' (T ∪ S) = a * u T + b := by
    intro S
    by_cases hS : S ⊆ R
    · obtain ⟨-, a, b, ha, hab⟩ := hr₀.unique hK (hr₁ S hS)
      exact ⟨a, b, fun _ => ⟨ha, hab⟩⟩
    · exact ⟨1, 0, fun h => absurd h hS⟩
  choose a b hab using hU
  have hpp : ∀ φ, InL V φ → p' φ = p φ := (hr₀.unique hK (hr₁ ∅ (Finset.empty_subset _))).1
  -- `a S = a ∅` for `S ⊆ R`
  have hconst : ∀ S ⊆ R, a S = a ∅ := by
    intro S hS
    obtain ⟨θ, hθV, hθ0, hθ1⟩ := hpV.exists_mid hfV
    have hnθ : p (∼θ) = 1 - p θ := hpV.neg hθV
    have ha₁ := (hab S hS).1
    have ha₂ := (hab ∅ (Finset.empty_subset _)).1
    set N := a S * p θ + a ∅ * p (∼θ) with hN
    have hNpos : 0 < N := by rw [hN, hnθ]; nlinarith
    set p'' : Fml P → ℝ := fun φ => (a S * p (φ ⋏ θ) + a ∅ * p (φ ⋏ ∼θ)) / N with hp''
    have hp''K : KProb κ V p'' :=
      { nonneg := fun φ hφ => div_nonneg (add_nonneg
          (mul_nonneg ha₁.le (hpV.nonneg _ (inL_conj.2 ⟨hφ, hθV⟩)))
          (mul_nonneg ha₂.le (hpV.nonneg _ (inL_conj.2 ⟨hφ, inL_neg.2 hθV⟩)))) hNpos.le
        top := by
          change (a S * p (⊤ ⋏ θ) + a ∅ * p (⊤ ⋏ ∼θ)) / N = 1
          rw [hpV.congr' (inL_conj.2 ⟨inL_top, hθV⟩) hθV fun w _ => by simp,
            hpV.congr' (inL_conj.2 ⟨inL_top, inL_neg.2 hθV⟩) (inL_neg.2 hθV) fun w _ => by simp,
            div_self hNpos.ne']
        congr := fun φ ψ hφ hψ h' => by
          change (a S * p (φ ⋏ θ) + a ∅ * p (φ ⋏ ∼θ)) / N = (a S * p (ψ ⋏ θ) + a ∅ * p (ψ ⋏ ∼θ)) / N
          rw [hpV.congr' (inL_conj.2 ⟨hφ, hθV⟩) (inL_conj.2 ⟨hψ, hθV⟩) fun w hw => by
              simp only [sat_conj, h' w hw],
            hpV.congr' (inL_conj.2 ⟨hφ, inL_neg.2 hθV⟩) (inL_conj.2 ⟨hψ, inL_neg.2 hθV⟩) fun w hw => by
              simp only [sat_conj, h' w hw]]
        add := fun φ ψ hφ hψ h' => by
          change (a S * p ((φ ⋎ ψ) ⋏ θ) + a ∅ * p ((φ ⋎ ψ) ⋏ ∼θ)) / N =
            (a S * p (φ ⋏ θ) + a ∅ * p (φ ⋏ ∼θ)) / N + (a S * p (ψ ⋏ θ) + a ∅ * p (ψ ⋏ ∼θ)) / N
          have e : ∀ χ, InL V χ → p ((φ ⋎ ψ) ⋏ χ) = p (φ ⋏ χ) + p (ψ ⋏ χ) := fun χ hχ => by
            rw [← hpV.add _ _ (inL_conj.2 ⟨hφ, hχ⟩) (inL_conj.2 ⟨hψ, hχ⟩) fun w hw ⟨h1, h2⟩ =>
              h' w hw ⟨(sat_conj.1 h1).1, (sat_conj.1 h2).1⟩]
            exact hpV.congr' (inL_conj.2 ⟨inL_disj.2 ⟨hφ, hψ⟩, hχ⟩)
              (inL_disj.2 ⟨inL_conj.2 ⟨hφ, hχ⟩, inL_conj.2 ⟨hψ, hχ⟩⟩) fun w _ => by simp; tauto
          rw [e θ hθV, e (∼θ) (inL_neg.2 hθV), ← add_div]; ring_nf }
    have hp''F : KFine κ V p'' := by
      intro ε hε
      obtain ⟨n, φ, hφV, hpart, hφε⟩ := hfV (ε * N / (a S + a ∅)) (by positivity)
      refine ⟨n, φ, hφV, hpart, fun i => ?_⟩
      change (a S * p (φ i ⋏ θ) + a ∅ * p (φ i ⋏ ∼θ)) / N < ε
      rw [div_lt_iff₀ hNpos]
      have e1 := hpV.conj_le (hφV i) hθV
      have e2 := hpV.conj_le (hφV i) (inL_neg.2 hθV)
      have e3 := hφε i
      rw [lt_div_iff₀ (by positivity)] at e3
      nlinarith
    -- the representation by `(u, p'')`
    have hkey : ∀ σ, Adm V Q σ → Val (Q ∪ R) u' p' (merge Q σ (mixF θ (cstF S) (cstF ∅))) =
        N * Val Q u p'' σ + (b S * p θ + b ∅ * p (∼θ)) := by
      intro σ hσ
      rw [hp'.val_merge_mix hQR hσ (hθV) hS (Finset.empty_subset _)]
      have hc1 : ∑ T ∈ Q.powerset, p (evt Q σ T ⋏ θ) = p θ := by
        rw [← hpV.sum_evt hθV hσ]; exact Finset.sum_congr rfl fun T _ => hpV.comm (inL_evt hσ) hθV
      have hc2 : ∑ T ∈ Q.powerset, p (evt Q σ T ⋏ ∼θ) = p (∼θ) := by
        rw [← hpV.sum_evt (inL_neg.2 hθV) hσ]
        exact Finset.sum_congr rfl fun T _ => hpV.comm (inL_evt hσ) (inL_neg.2 hθV)
      unfold Val
      rw [Finset.mul_sum, ← hc1, ← hc2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [hpp _ (inL_conj.2 ⟨inL_evt hσ, hθV⟩), hpp _ (inL_conj.2 ⟨inL_evt hσ, inL_neg.2 hθV⟩),
        (hab S hS).2 T hT, (hab ∅ (Finset.empty_subset _)).2 T hT]
      change _ = N * (u T * ((a S * p (evt Q σ T ⋏ θ) + a ∅ * p (evt Q σ T ⋏ ∼θ)) / N)) + _
      field_simp
      ring
    have hr₂ : RepOn pref κ Q V u p'' := by
      refine ⟨hrep.nc, hp''K, hp''F, fun σ σ' hσ hσ' => ?_⟩
      have hρ : Adm V R (mixF θ (cstF S) (cstF ∅)) := adm_mixF hθV adm_cstF adm_cstF
      rw [sep_apply hA hQR hg hQne hRne hσ hσ' hρ, hrep'.rep (adm_merge hσ hρ) (adm_merge hσ' hρ),
        hkey σ hσ, hkey σ' hσ', add_le_add_iff_right, mul_le_mul_iff_of_pos_left hNpos]
    have h3 := (hr₀.unique hK hr₂).1
    have hθθ := h3 θ hθV
    have hnn := h3 (∼θ) (inL_neg.2 hθV)
    change (a S * p (θ ⋏ θ) + a ∅ * p (θ ⋏ ∼θ)) / N = p θ at hθθ
    change (a S * p (∼θ ⋏ θ) + a ∅ * p (∼θ ⋏ ∼θ)) / N = p (∼θ) at hnn
    rw [hpV.congr' (inL_conj.2 ⟨hθV, hθV⟩) hθV fun w _ => by simp,
      hpV.eq_zero (inL_conj.2 ⟨hθV, inL_neg.2 hθV⟩) fun w _ => by simp] at hθθ
    rw [hpV.eq_zero (inL_conj.2 ⟨inL_neg.2 hθV, hθV⟩) (fun w _ => by simp),
      hpV.congr' (inL_conj.2 ⟨inL_neg.2 hθV, inL_neg.2 hθV⟩) (inL_neg.2 hθV) fun w _ => by simp] at hnn
    have hnθpos : 0 < p (∼θ) := by rw [hnθ]; linarith
    rw [div_eq_iff hNpos.ne'] at hθθ hnn
    have e1 : a S = N := by nlinarith
    have e2 : a ∅ = N := by nlinarith
    rw [e1, e2]
  refine ⟨hpp, a ∅, (hab ∅ (Finset.empty_subset _)).1, b, fun T hT S hS => ?_⟩
  rw [(hab S hS).2 T (Finset.mem_powerset.2 hT), hconst S hS]

end sep


/-! ### Lemma `additive` -/

section additive
variable {κ : Fml P} {Q : Finset P} {u : Finset P → ℝ} {p : Fml P → ℝ}

theorem singleton_nonempty' (q : P) : ({q} : Finset P).Nonempty := ⟨q, Finset.mem_singleton_self q⟩

theorem eq_insert_erase {q : P} (hq : q ∈ Q) : Q = {q} ∪ Q.erase q := by
  rw [← Finset.insert_eq, Finset.insert_erase hq]

theorem disjoint_erase (q : P) : Disjoint ({q} : Finset P) (Q.erase q) :=
  Finset.disjoint_singleton_left.2 (Finset.notMem_erase q Q)

theorem eq_singleton_of_erase {q : P} (hq : q ∈ Q) (hR : ¬ (Q.erase q).Nonempty) : Q = {q} := by
  rw [Finset.not_nonempty_iff_eq_empty] at hR
  rw [← Finset.insert_erase hq, hR]; rfl

theorem ne_of_nc_singleton {q : P} (h : ∃ T ∈ ({q} : Finset P).powerset, ∃ T' ∈ ({q} : Finset P).powerset,
    u T ≠ u T') : u {q} - u ∅ ≠ 0 := by
  obtain ⟨T, hT, T', hT', hne⟩ := h
  rw [Finset.mem_powerset, Finset.subset_singleton_iff] at hT hT'
  intro h0
  rcases hT with rfl | rfl <;> rcases hT' with rfl | rfl <;> first | exact hne rfl | (apply hne; linarith)

/-- Lemma `additive`, one coordinate at a time. -/
theorem additive_step (hK : Kopylov.Theorem31.{u, u}) (hA : SEUAxioms pref) (hg : Good κ Q)
    (hrep : IsRep pref κ Q u p) {q : P} (hq : q ∈ Q) :
    (∀ S ⊆ Q.erase q, u (insert q S) - u S = u {q} - u ∅) ∧
      (u {q} - u ∅ ≠ 0 ↔ NonTrivial pref (canon κ {q})) := by
  have hgq : Good κ {q} := hg.mono (singleton_nonempty' q) (Finset.singleton_subset_iff.2 hq)
  by_cases hR : (Q.erase q).Nonempty
  · have hQ := eq_insert_erase hq
    rw [hQ] at hrep hg
    by_cases hnt : NonTrivial pref (canon κ {q})
    · obtain ⟨u₁, p₁, hrep₁⟩ := exists_isRep hK hA hgq hnt
      obtain ⟨-, a, ha, b, hab⟩ := sep_nontrivial hK hA (disjoint_erase q) hg (singleton_nonempty' q) hR
        hrep₁ hrep
      have key : ∀ S ⊆ Q.erase q, u (insert q S) - u S = a * (u₁ {q} - u₁ ∅) := fun S hS => by
        have e1 := hab {q} subset_rfl S hS
        have e2 := hab ∅ (Finset.empty_subset _) S hS
        rw [← Finset.insert_eq] at e1
        rw [Finset.empty_union] at e2
        rw [e1, e2]; ring
      have h0 := key ∅ (Finset.empty_subset _)
      have h0' : insert q (∅ : Finset P) = {q} := rfl
      rw [h0'] at h0
      refine ⟨fun S hS => (key S hS).trans h0.symm, ⟨fun _ => hnt, fun _ => ?_⟩⟩
      rw [h0]
      exact mul_ne_zero ha.ne' (ne_of_nc_singleton hrep₁.nc)
    · have e : ∀ S ⊆ Q.erase q, u (insert q S) = u S := fun S hS => by
        have := sep_trivial hA (disjoint_erase q) hg (singleton_nonempty' q) hR hnt hrep (T := {q})
          (T' := ∅) subset_rfl (Finset.empty_subset _) hS
        rwa [← Finset.insert_eq, Finset.empty_union] at this
      have e0 : u {q} = u ∅ := e ∅ (Finset.empty_subset _)
      refine ⟨fun S hS => by rw [e S hS, e0, sub_self, sub_self], ⟨fun h => absurd (by rw [e0]; ring) h, fun h => absurd h hnt⟩⟩
  · have hQ := eq_singleton_of_erase hq hR
    subst hQ
    refine ⟨fun S hS => ?_, ⟨fun _ => hrep.nontrivial, fun _ => ne_of_nc_singleton hrep.nc⟩⟩
    rw [Finset.erase_singleton, Finset.subset_empty] at hS
    subst hS; rfl

/-- **Lemma `additive`**. -/
theorem additive (hK : Kopylov.Theorem31.{u, u}) (hA : SEUAxioms pref) (hg : Good κ Q)
    (hrep : IsRep pref κ Q u p) : ∀ T ⊆ Q, u T - u ∅ = ∑ q ∈ T, (u {q} - u ∅) := by
  intro T hT
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T' ha ih =>
    have hT' : T' ⊆ Q := (Finset.subset_insert a T').trans hT
    have haQ : a ∈ Q := hT (Finset.mem_insert_self a T')
    have hsub : T' ⊆ Q.erase a := fun x hx => Finset.mem_erase.2 ⟨fun h => ha (h ▸ hx), hT' hx⟩
    rw [Finset.sum_insert ha, ← ih hT', ← (additive_step hK hA hg hrep haQ).1 T' hsub]; ring

end additive

/-! ### Sufficiency, Step 1: non-trivial problems -/

/-- `N := {q : 𝒜(⊤, {q}) is non-trivial}`. -/
def NSet (pref : Set (Set (Fml P)) → Set (Fml P) → Set (Fml P) → Prop) : Set P :=
  {q | NonTrivial pref (canon ⊤ {q})}

section steps
variable {κ : Fml P} {Q : Finset P} {u : Finset P → ℝ} {p : Fml P → ℝ}

theorem good_top (hQ : Q.Nonempty) : Good (⊤ : Fml P) Q := ⟨hQ, inL_top, ⟨fun _ => false, trivial⟩⟩

theorem top_conj_iff (κ : Fml P) : ∀ w, Sat w (⊤ ⋏ κ) ↔ Sat w κ := fun w => by simp

theorem nontrivial_kappa_iff (hK : Kopylov.Theorem31.{u, u}) (hA : SEUAxioms pref) (h : Good κ Q) :
    NonTrivial pref (canon κ Q) ↔ NonTrivial pref (canon ⊤ Q) := by
  have hgT := good_top (P := P) h.ne
  constructor
  · rintro ⟨A, hA', B, hB, hst⟩
    have := canon_InD hgT
    have hlearn : learn (canon ⊤ Q) κ = canon κ Q := by
      rw [learn_canon h.inL (fun w _ => Iff.rfl), canon_congr_kappa (top_conj_iff κ)]
    rw [← hlearn] at hA' hB hst
    obtain ⟨A₀, hA₀, rfl⟩ := hA'
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    have hκev : κ ∈ events (canon ⊤ Q) := inL_mem_events h.inL
    have hκc : ∼κ ∉ ctx (canon ⊤ Q) := by
      rw [ctx_canon]; intro hn
      obtain ⟨w, hw⟩ := h.cons
      exact (sat_neg.1 (mem_Cn.1 hn w (by simp))) hw
    refine ⟨A₀ ◃κ▹ A₀, hκev A₀ hA₀ A₀ hA₀, B₀ ◃κ▹ A₀, hκev B₀ hB₀ A₀ hA₀, ?_⟩
    unfold Strict at hst ⊢
    rwa [hA.update _ κ hκev hκc _ hA₀ _ hB₀ _ hA₀, hA.update _ κ hκev hκc _ hB₀ _ hA₀ _ hA₀] at hst
  · intro hnt
    obtain ⟨u, p, hrep⟩ := exists_isRep hK hA hgT hnt
    have := hrep.update hA hgT h.inL (by obtain ⟨w, hw⟩ := h.cons; exact ⟨w, by simp [hw]⟩)
    exact (this.congr_kappa (top_conj_iff κ)).nontrivial

theorem nontrivial_top_iff (hK : Kopylov.Theorem31.{u, u}) (hA : SEUAxioms pref) (hQ : Q.Nonempty) :
    NonTrivial pref (canon ⊤ Q) ↔ ∃ q ∈ Q, q ∈ NSet pref := by
  constructor
  · intro hnt
    obtain ⟨u, p, hrep⟩ := exists_isRep hK hA (good_top hQ) hnt
    by_contra hcon; push Not at hcon
    obtain ⟨T, hT, T', hT', hne⟩ := hrep.nc
    have hadd := additive hK hA (good_top hQ) hrep
    have hc0 : ∀ q ∈ Q, u {q} - u ∅ = 0 := fun q hq => by
      by_contra h; exact hcon q hq ((additive_step hK hA (good_top hQ) hrep hq).2.1 h)
    rw [Finset.mem_powerset] at hT hT'
    have e1 := hadd T hT
    have e2 := hadd T' hT'
    rw [Finset.sum_eq_zero fun q hq => hc0 q (hT hq)] at e1
    rw [Finset.sum_eq_zero fun q hq => hc0 q (hT' hq)] at e2
    exact hne (by linarith)
  · rintro ⟨q, hq, hqN⟩
    by_cases hR : (Q.erase q).Nonempty
    · obtain ⟨u, p, hrep⟩ := exists_isRep hK hA (good_top (singleton_nonempty' q)) hqN
      have hQ' := eq_insert_erase hq
      rw [hQ']
      exact nontrivial_union hA (disjoint_erase q) (good_top (by rw [← hQ']; exact hQ))
        (singleton_nonempty' q) hR hrep
    · rw [eq_singleton_of_erase hq hR]; exact hqN

/-- Step 1: `N` is infinite. -/
theorem NSet_infinite (hK : Kopylov.Theorem31.{u, u}) (hA : SEUAxioms pref) : (NSet pref).Infinite := by
  intro hfin
  obtain ⟨𝒜, i𝒜, hnt, hdis⟩ := hA.nontriv _ hfin
  obtain ⟨κ, Q, hQ, hg, -, rfl⟩ := exists_canon 𝒜
  rw [nontrivial_kappa_iff hK hA hg, nontrivial_top_iff hK hA hg.ne] at hnt
  obtain ⟨q, hq, hqN⟩ := hnt
  exact Set.disjoint_left.1 hdis (show q ∈ outVars (canon κ Q) by rw [← hQ]; exact hq) hqN

/-- Non-triviality of `𝒜(κ, Q)` is decided by `N`. -/
theorem nontrivial_iff (hK : Kopylov.Theorem31.{u, u}) (hA : SEUAxioms pref) (h : Good κ Q) :
    NonTrivial pref (canon κ Q) ↔ ∃ q ∈ Q, q ∈ NSet pref := by
  rw [nontrivial_kappa_iff hK hA h, nontrivial_top_iff hK hA h.ne]

/-! ### Comparing representations -/

/-- Two representations of the same canonical problem. -/
theorem IsRep.unique' (hK : Kopylov.Theorem31.{u, u}) {u' : Finset P → ℝ} {p' : Fml P → ℝ}
    (h₁ : IsRep pref κ Q u p) (h₂ : IsRep pref κ Q u' p') :
    (∀ φ, InL (↑Q)ᶜ φ → p' φ = p φ) ∧ ∃ a b : ℝ, 0 < a ∧ ∀ T ⊆ Q, u' T = a * u T + b := by
  obtain ⟨hp, a, b, ha, hab⟩ := h₁.unique hK h₂
  exact ⟨hp, a, b, ha, fun T hT => hab T (Finset.mem_powerset.2 hT)⟩

/-- Lemma A: the coefficients of `𝒜(κ, Q)` and `𝒜(κ, Q')`, `Q ⊆ Q'`, are proportional on `Q`. -/
theorem coeff_mono (hK : Kopylov.Theorem31.{u, u}) (hA : SEUAxioms pref) {Q' : Finset P}
    (hg : Good κ Q') (hQ : Q.Nonempty) (hsub : Q ⊆ Q') {u' : Finset P → ℝ} {p' : Fml P → ℝ}
    (h₁ : IsRep pref κ Q u p) (h₂ : IsRep pref κ Q' u' p') :
    ∃ a : ℝ, 0 < a ∧ ∀ q ∈ Q, u' {q} - u' ∅ = a * (u {q} - u ∅) := by
  by_cases hR : (Q' \ Q).Nonempty
  · have hQ' : Q' = Q ∪ (Q' \ Q) := (Finset.union_sdiff_of_subset hsub).symm
    rw [hQ'] at h₂ hg
    obtain ⟨-, a, ha, b, hab⟩ := sep_nontrivial hK hA Finset.disjoint_sdiff hg hQ hR h₁ h₂
    refine ⟨a, ha, fun q hq => ?_⟩
    have e1 := hab {q} (Finset.singleton_subset_iff.2 hq) ∅ (Finset.empty_subset _)
    have e2 := hab ∅ (Finset.empty_subset _) ∅ (Finset.empty_subset _)
    rw [Finset.union_empty] at e1 e2
    rw [e1, e2]; ring
  · have hQ' : Q' = Q := by
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hR
      exact Finset.Subset.antisymm hR hsub
    subst hQ'
    obtain ⟨-, a, b, ha, hab⟩ := h₁.unique' hK h₂
    refine ⟨a, ha, fun q hq => ?_⟩
    rw [hab {q} (Finset.singleton_subset_iff.2 hq), hab ∅ (Finset.empty_subset _)]; ring

/-- Lemma B: changing the context only rescales utility differences. -/
theorem coeff_kappa (hK : Kopylov.Theorem31.{u, u}) (hA : SEUAxioms pref) (h : Good κ Q)
    {u₀ : Finset P → ℝ} {p₀ : Fml P → ℝ} (h₀ : IsRep pref ⊤ Q u₀ p₀) (h₁ : IsRep pref κ Q u p) :
    (∃ a : ℝ, 0 < a ∧ ∀ T ⊆ Q, u T - u ∅ = a * (u₀ T - u₀ ∅)) ∧
      ∀ ρ, InL (↑Q)ᶜ ρ → p ρ = p₀ (ρ ⋏ κ) / p₀ κ := by
  have hup : IsRep pref κ Q u₀ (fun ρ => p₀ (ρ ⋏ κ) / p₀ κ) :=
    RepOn.congr_kappa (IsRep.update hA (good_top h.ne) h₀ h.inL
      (by obtain ⟨w, hw⟩ := h.cons; exact ⟨w, by simp [hw]⟩)) (top_conj_iff κ)
  obtain ⟨hpp, a, b, ha, hab⟩ := IsRep.unique' hK hup h₁
  refine ⟨⟨a, ha, fun T hT => ?_⟩, fun ρ hρ => hpp ρ hρ⟩
  rw [hab T hT, hab ∅ (Finset.empty_subset _)]; ring

end steps


/-! ### The expected utility of an action, computed in canonical form -/

section bridge
variable {μ : Fml P → ℝ} {κ : Fml P} {Q : Finset P}

/-- `f_A` (`actOf`) is the act representing `A` in the sense of Theorem 2. -/
theorem represents_actOf {𝒜 : Set (Set (Fml P))} [InD 𝒜] [Fintype (outVars 𝒜)] {A : Set (Fml P)}
    (hA : A ∈ 𝒜) : Represents (actOf 𝒜 A) A := by
  obtain ⟨f, hf⟩ := exists_rep InD.exo InD.det hA
  have : actOf 𝒜 A = f := funext fun ω => funext fun q => by
    simp only [actOf]
    exact Bool.eq_iff_iff.2 (by rw [decide_eq_true_iff]; exact var_mem_plus_iff hA hf ω q)
  rwa [this]

/-- The constant action `x` is `C_𝒜 + τ_x`. -/
theorem cst_eq_tau {𝒜 : Set (Set (Fml P))} [DecisionProblem 𝒜] [Fintype (outVars 𝒜)] (x : Outcome 𝒜) :
    cst 𝒜 x = ctx 𝒜 + tau x := by
  refine (isAction_plus _ _).ext' (isAction_plus_fml _ _) (ext fun w => ?_)
  rw [Mods_plus, Mods_plus_fml]
  simp only [mem_inter_iff, mem_ofPred_eq, sat_tau, mem_Mods, forall_mem_range, sat_lit]

/-- `μ(φ | C)` does not depend on the choice of `κ` with `C = Cn(κ)`. -/
theorem condProb_eq (hμ : IsProbability μ) {C : Set (Fml P)} (hC : C = Cn {κ}) (φ : Fml P) :
    condProb μ C φ = μ (φ ⋏ κ) / μ κ := by
  have h : ∃ κ' : Fml P, C = Cn {κ'} := ⟨κ, hC⟩
  rw [condProb, dite_eq_left h]
  have e : Cn {h.choose} = Cn {κ} := h.choose_spec.symm.trans hC
  have h1 : κ ∈ Cn {h.choose} := by rw [e]; exact subset_Cn (mem_singleton κ)
  have h2 : h.choose ∈ Cn {κ} := by rw [← e]; exact subset_Cn (mem_singleton _)
  have hk : ∀ w, Sat w h.choose ↔ Sat w κ := fun w =>
    ⟨fun hw => h1 w (by simpa using hw), fun hw => h2 w (by simpa using hw)⟩
  rw [hμ.congr (φ ⋏ h.choose) (φ ⋏ κ) fun w => by simp [hk w],
    hμ.congr h.choose κ fun w => by simp [hk w]]

/-- `μ_𝒜([e]) = μ(e | C_𝒜)`. -/
theorem muA_eq {𝒜 : Set (Set (Fml P))} [DecisionProblem 𝒜] (hμ : IsProbability μ)
    (hctx : ctx 𝒜 = Cn {κ}) {e : Fml P} (he : e ∈ events 𝒜) :
    muA 𝒜 μ {ω | e ∈ ω.1} = μ (e ⋏ κ) / μ κ := by
  have h : ∃ σ ∈ events 𝒜, {ω : State 𝒜 | e ∈ ω.1} = {ω | σ ∈ ω.1} := ⟨e, he, rfl⟩
  rw [muA, dite_eq_left h, condProb_eq hμ hctx]
  obtain ⟨hσ, hσe⟩ := h.choose_spec
  have h1 := (stone_subset hσ he).1 fun ω hω => (Set.ext_iff.1 hσe ω).2 hω
  have h2 := (stone_subset he hσ).1 fun ω hω => (Set.ext_iff.1 hσe ω).1 hω
  rw [hctx] at h1 h2
  congr 1
  exact hμ.congr _ _ fun w => by
    simp only [sat_iff, sat_conj]
    constructor
    · rintro ⟨hs, hk⟩; exact ⟨sat_imp.1 (mem_Cn.1 h1 w (by simpa using hk)) hs, hk⟩
    · rintro ⟨hs, hk⟩; exact ⟨sat_imp.1 (mem_Cn.1 h2 w (by simpa using hk)) hs, hk⟩

theorem mem_toT (x : Outcome (canon κ Q)) {q : P} :
    q ∈ toT (canon κ Q) Q x ↔ q ∈ Q ∧ ∃ hq : q ∈ outVars (canon κ Q), x ⟨q, hq⟩ = true := by
  simp [toT]

theorem uOut_eq (h : Good κ Q) (U : P → ℝ) (x : Outcome (canon κ Q)) :
    uOut (canon κ Q) U x = ∑ q ∈ toT (canon κ Q) Q x, U q := by
  have hO := outVars_canon h
  have hmem : ∀ q : outVars (canon κ Q), q.1 ∈ Q := fun q => (Set.ext_iff.1 hO q.1).1 q.2
  have hbij : Function.Bijective (fun q : outVars (canon κ Q) => (⟨q.1, hmem q⟩ : Q)) :=
    ⟨fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab),
     fun q => ⟨⟨q.1, (Set.ext_iff.1 hO q.1).2 q.2⟩, rfl⟩⟩
  have e1 : uOut (canon κ Q) U x = ∑ᶠ q : Q, (if q.1 ∈ toT (canon κ Q) Q x then U q.1 else 0) := by
    unfold uOut
    refine finsum_eq_of_bijective _ hbij fun q => ?_
    have : q.1 ∈ toT (canon κ Q) Q x ↔ x q = true := by
      rw [mem_toT]; exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hmem q, q.2, h⟩⟩
    change (if x q = true then U q.1 else 0) = if q.1 ∈ toT (canon κ Q) Q x then U q.1 else 0
    simp only [this]
  rw [e1, finsum_eq_sum_of_fintype,
    Finset.sum_coe_sort Q (fun q => if q ∈ toT (canon κ Q) Q x then U q else 0), ← Finset.sum_filter]
  congr 1
  ext q; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hq => toT_subset x hq

/-- The expected utility of `⟨κ, σ⟩`, equation (★), in canonical form. -/
theorem seu_canon (h : Good κ Q) (hμ : IsProbability μ) (U : P → ℝ) {σ : P → Fml P}
    (hσ : Adm (↑Q)ᶜ Q σ) : SEU (canon κ Q) U μ (gen κ Q σ) =
      ∑ T ∈ Q.powerset, (∑ q ∈ T, U q) * (μ (evt Q σ T ⋏ κ) / μ κ) := by
  have := canon_InD h
  have hO := outVars_canon h
  have hmem : ∀ q : outVars (canon κ Q), q.1 ∈ Q := fun q => (Set.ext_iff.1 hO q.1).1 q.2
  have hA : gen κ Q σ ∈ canon κ Q := gen_mem_canon hσ
  have hσE : ∀ q ∈ Q, σ q ∈ events (canon κ Q) := fun q hq => inL_mem_events (hσ q hq)
  have hgen : ∀ q ∈ Q, (var q ⇔ σ q) ∈ gen κ Q σ := fun q hq => mem_gen.2 fun w _ hw => sat_iff.2 (hw q hq)
  have hevE : ∀ T, evt Q σ T ∈ events (canon κ Q) := fun T => inL_mem_events (inL_evt hσ)
  -- `f_A⁻¹(x) = [τ_x[σ]]`
  have hpre : ∀ x : Outcome (canon κ Q),
      actOf (canon κ Q) (gen κ Q σ) ⁻¹' {x} = {ω | evt Q σ (toT (canon κ Q) Q x) ∈ ω.1} := by
    intro x
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    unfold evt
    rw [ω.bigConj_mem_iff fun q hq => by
      split_ifs; exacts [hσE q hq, events_isSubalgebra.neg_mem (hσE q hq)]]
    have hvar : ∀ q : outVars (canon κ Q), var q.1 ∈ gen κ Q σ + ω.1 ↔ σ q.1 ∈ ω.1 := fun q =>
      (eventmap_state InD.exo InD.det hA (hσE q.1 (hmem q)) (hgen q.1 (hmem q)) ω).symm
    constructor
    · rintro rfl q hq
      have hq' : q ∈ outVars (canon κ Q) := by rw [hO]; exact hq
      have := hvar ⟨q, hq'⟩
      split_ifs with hT
      · rw [mem_toT] at hT; obtain ⟨-, hq', hx⟩ := hT
        simp only [actOf, decide_eq_true_iff] at hx; exact this.1 hx
      · rw [ω.neg_mem_iff (hσE q hq)]
        intro hs; apply hT; rw [mem_toT]
        exact ⟨hq, hq', by simp only [actOf, decide_eq_true_iff]; exact this.2 hs⟩
    · intro H
      funext q
      have hq := hmem q
      have e := H q.1 hq
      unfold actOf
      by_cases hT : q.1 ∈ toT (canon κ Q) Q x
      · rw [ite_eq_left hT] at e
        rw [mem_toT] at hT; obtain ⟨-, hq', hx⟩ := hT
        rw [decide_eq_true ((hvar q).2 e)]; exact hx.symm
      · rw [ite_eq_right hT, ω.neg_mem_iff (hσE q.1 hq)] at e
        have hx : x q = false := by
          cases hxq : x q
          · rfl
          · exact absurd ((mem_toT x).2 ⟨hq, q.2, hxq⟩) hT
        rw [decide_eq_false fun hv => e ((hvar q).1 hv), hx]
  unfold SEU
  rw [finsum_eq_of_bijective (g := fun T : Q.powerset => (∑ q ∈ T.1, U q) * (μ (evt Q σ T.1 ⋏ κ) / μ κ))
    (fun x => ⟨toT (canon κ Q) Q x, Finset.mem_powerset.2 (toT_subset x)⟩)
    ⟨fun a b hab => by
        have := congrArg Subtype.val hab
        simp only at this
        rw [← outOf_toT h a, ← outOf_toT h b, this],
      fun T => ⟨outOf _ T.1, Subtype.ext (toT_outOf h (Finset.mem_powerset.1 T.2))⟩⟩
    fun x => by rw [uOut_eq h, hpre, muA_eq (𝒜 := canon κ Q) hμ ctx_canon (hevE _)]]
  rw [finsum_eq_sum_of_fintype, Finset.sum_coe_sort Q.powerset
    (fun T => (∑ q ∈ T, U q) * (μ (evt Q σ T ⋏ κ) / μ κ))]

end bridge


/-! ### Sufficiency, Steps 2–4 -/

/-- A chosen representation of `𝒜(κ, Q)` (when one exists). -/
def repU (pref : Set (Set (Fml P)) → Set (Fml P) → Set (Fml P) → Prop) (κ : Fml P) (Q : Finset P) :
    Finset P → ℝ :=
  if h : ∃ u p, IsRep pref κ Q u p then h.choose else fun _ => 0

/-- A chosen representation of `𝒜(κ, Q)` (when one exists). -/
def repP (pref : Set (Set (Fml P)) → Set (Fml P) → Set (Fml P) → Prop) (κ : Fml P) (Q : Finset P) :
    Fml P → ℝ :=
  if h : ∃ u p, IsRep pref κ Q u p then h.choose_spec.choose else fun _ => 0

theorem rep_spec {κ : Fml P} {Q : Finset P} (h : ∃ u p, IsRep pref κ Q u p) :
    IsRep pref κ Q (repU pref κ Q) (repP pref κ Q) := by
  unfold repU repP; rw [dite_eq_left h, dite_eq_left h]; exact h.choose_spec.choose_spec

/-- Step 2: the utility of `q`, normalized at `q₀`. -/
def Uq (pref : Set (Set (Fml P)) → Set (Fml P) → Set (Fml P) → Prop) (q₀ q : P) : ℝ :=
  (repU pref ⊤ (insert q₀ {q}) {q} - repU pref ⊤ (insert q₀ {q}) ∅) /
    |repU pref ⊤ (insert q₀ {q}) {q₀} - repU pref ⊤ (insert q₀ {q}) ∅|

/-- Step 3: the probability of `φ`, read off `𝒜(⊤, {q})` for some `q ∈ N` not occurring in `φ`. -/
def muN (pref : Set (Set (Fml P)) → Set (Fml P) → Set (Fml P) → Prop) (φ : Fml P) : ℝ :=
  if h : ∃ q ∈ NSet pref, q ∉ vars φ then repP pref ⊤ {h.choose} φ else 0

theorem inL_of_not_mem_vars {S : Finset P} {φ : Fml P} (h : ∀ q ∈ S, q ∉ vars φ) : InL (↑S)ᶜ φ :=
  inL_iff_vars.2 fun x hx hxS => h x hxS hx

theorem not_mem_vars_of_inL {S : Finset P} {φ : Fml P} (h : InL (↑S)ᶜ φ) {q : P} (hq : q ∈ S) :
    q ∉ vars φ := fun hv => inL_iff_vars.1 h hv hq

section
variable (hK : Kopylov.Theorem31.{u, u}) (hA : SEUAxioms pref)
include hK hA

theorem rep_top_single {q : P} (hq : q ∈ NSet pref) :
    IsRep pref ⊤ {q} (repU pref ⊤ {q}) (repP pref ⊤ {q}) :=
  rep_spec (exists_isRep hK hA (good_top (singleton_nonempty' q)) hq)

/-- Lemma D: the probabilities read off `𝒜(⊤, {q})` and `𝒜(⊤, {q'})` agree. -/
theorem repP_agree {q q' : P} (hq : q ∈ NSet pref) (hq' : q' ∈ NSet pref) {φ : Fml P}
    (hφ : q ∉ vars φ) (hφ' : q' ∉ vars φ) : repP pref ⊤ {q} φ = repP pref ⊤ {q'} φ := by
  by_cases hqq : q = q'
  · rw [hqq]
  have h₁ := rep_top_single hK hA hq
  have h₂ := rep_top_single hK hA hq'
  have hdis : Disjoint ({q} : Finset P) {q'} := Finset.disjoint_singleton.2 hqq
  have hg : Good (⊤ : Fml P) ({q} ∪ {q'}) := good_top ⟨q, by simp⟩
  obtain ⟨u'', p'', h''⟩ := exists_isRep hK hA hg
    (nontrivial_union hA hdis hg (singleton_nonempty' q) (singleton_nonempty' q') h₁)
  have e1 := (sep_nontrivial hK hA hdis hg (singleton_nonempty' q) (singleton_nonempty' q') h₁ h'').1
  have hcomm : ({q'} : Finset P) ∪ {q} = {q} ∪ {q'} := Finset.union_comm _ _
  have hg' : Good (⊤ : Fml P) ({q'} ∪ {q}) := by rw [hcomm]; exact hg
  have h''' : IsRep pref ⊤ ({q'} ∪ {q}) u'' p'' := by rw [hcomm]; exact h''
  have e2 := (sep_nontrivial hK hA hdis.symm hg' (singleton_nonempty' q') (singleton_nonempty' q) h₂ h''').1
  have hφL : InL (↑(({q} : Finset P) ∪ {q'}))ᶜ φ :=
    inL_of_not_mem_vars (S := ({q} : Finset P) ∪ {q'}) fun x hx => by
      rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [hφ, hφ']
  rw [← e1 φ hφL, e2 φ (by rw [hcomm]; exact hφL)]

theorem muN_eq {q : P} (hq : q ∈ NSet pref) {φ : Fml P} (hφ : q ∉ vars φ) :
    muN pref φ = repP pref ⊤ {q} φ := by
  have h : ∃ q ∈ NSet pref, q ∉ vars φ := ⟨q, hq, hφ⟩
  rw [muN, dite_eq_left h]
  exact repP_agree hK hA h.choose_spec.1 hq h.choose_spec.2 hφ

theorem muN_isProbability : IsProbability (muN pref) := by
  have hN := NSet_infinite hK hA
  have pick : ∀ s : Finset P, ∃ q ∈ NSet pref, q ∉ s := fun s => hN.exists_notMem_finset s
  have hL : ∀ {q : P} {φ : Fml P}, q ∉ vars φ → InL (↑({q} : Finset P))ᶜ φ := fun hq =>
    inL_of_not_mem_vars fun x hx => by rw [Finset.mem_singleton] at hx; subst hx; exact hq
  refine ⟨fun φ => ?_, fun φ => ?_, ?_, fun φ ψ h => ?_, fun φ ψ h => ?_⟩
  · obtain ⟨q, hq, hqφ⟩ := pick (vars φ)
    rw [muN_eq hK hA hq hqφ]; exact (rep_top_single hK hA hq).prob.nonneg φ (hL hqφ)
  · obtain ⟨q, hq, hqφ⟩ := pick (vars φ)
    rw [muN_eq hK hA hq hqφ]; exact (rep_top_single hK hA hq).prob.le_one (hL hqφ)
  · obtain ⟨q, hq, -⟩ := pick ∅
    rw [muN_eq hK hA hq (by simp [vars])]; exact (rep_top_single hK hA hq).prob.top
  · obtain ⟨q, hq, hqφ⟩ := pick (vars φ ∪ vars ψ)
    rw [Finset.mem_union, not_or] at hqφ
    rw [muN_eq hK hA hq hqφ.1, muN_eq hK hA hq hqφ.2]
    exact (rep_top_single hK hA hq).prob.congr' (hL hqφ.1) (hL hqφ.2) fun w _ => sat_iff.1 (h w)
  · obtain ⟨q, hq, hqφ⟩ := pick (vars φ ∪ vars ψ)
    rw [Finset.mem_union, not_or] at hqφ
    have hqd : q ∉ vars (φ ⋎ ψ) := by
      change q ∉ vars φ ∪ vars ψ; rw [Finset.mem_union, not_or]; exact hqφ
    rw [muN_eq hK hA hq hqd, muN_eq hK hA hq hqφ.1, muN_eq hK hA hq hqφ.2]
    exact (rep_top_single hK hA hq).prob.add φ ψ (hL hqφ.1) (hL hqφ.2) fun w _ => sat_neg.1 (h w)

theorem muN_fine : FinelyRanged (muN pref) := by
  intro ε hε
  obtain ⟨q, hq⟩ := (NSet_infinite hK hA).nonempty
  have hr := rep_top_single hK hA hq
  obtain ⟨n, φ, hφV, ⟨hcov, hdis⟩, hφε⟩ := hr.fine ε hε
  refine ⟨n, φ, fun w => ?_, fun i j hij w => sat_neg.2 (hdis i j hij w trivial), fun i => ?_⟩
  · obtain ⟨i, hi⟩ := hcov w trivial; exact sat_bigDisj.2 ⟨i, Finset.mem_univ _, hi⟩
  · rw [muN_eq hK hA hq (not_mem_vars_of_inL (hφV i) (Finset.mem_singleton_self q))]; exact hφε i

theorem muN_full : FullSupport (muN pref) := by
  rintro φ ⟨w, hw⟩
  obtain ⟨q, hq, hqφ⟩ := (NSet_infinite hK hA).exists_notMem_finset (vars φ)
  have hr := rep_top_single hK hA hq
  rw [muN_eq hK hA hq hqφ]
  have := canon_InD (good_top (P := P) (singleton_nonempty' q))
  have hφL : InL (↑({q} : Finset P))ᶜ φ :=
    inL_of_not_mem_vars fun x hx => by rw [Finset.mem_singleton] at hx; subst hx; exact hqφ
  have hnn := hA.full _ hr.nontrivial φ (inL_mem_events hφL) (by
    rw [ctx_canon]; intro hn; exact (sat_neg.1 (mem_Cn.1 hn w (by simp))) hw)
  rw [hr.isNull_iff hφL] at hnn
  exact lt_of_le_of_ne (hr.prob.nonneg φ hφL) (Ne.symm hnn)

/-- The probabilities of `𝒜(⊤, Q)` agree with those read off `𝒜(⊤, {q})` for `q ∈ Q`. -/
theorem top_rep_agree {Q : Finset P} {q : P} (hqQ : q ∈ Q) (hqN : q ∈ NSet pref) {u₀ : Finset P → ℝ}
    {p₀ : Fml P → ℝ} (h₀ : IsRep pref ⊤ Q u₀ p₀) :
    ∀ χ, InL (↑Q)ᶜ χ → p₀ χ = repP pref ⊤ {q} χ := by
  have h₁ := rep_top_single hK hA hqN
  by_cases hR : (Q.erase q).Nonempty
  · have hQ := eq_insert_erase hqQ
    have hg : Good (⊤ : Fml P) ({q} ∪ Q.erase q) := good_top ⟨q, by simp⟩
    rw [hQ] at h₀ ⊢
    exact (sep_nontrivial hK hA (disjoint_erase q) hg (singleton_nonempty' q) hR h₁ h₀).1
  · have hQ := eq_singleton_of_erase hqQ hR
    subst hQ
    exact (IsRep.unique' hK h₁ h₀).1

/-- Step 3 (claim): every representation of a non-trivial `𝒜(κ, Q)` conditions `μ` on `κ`. -/
theorem rep_prob_eq {κ : Fml P} {Q : Finset P} (h : Good κ Q) {u : Finset P → ℝ} {p : Fml P → ℝ}
    (hrep : IsRep pref κ Q u p) : ∀ ρ, InL (↑Q)ᶜ ρ → p ρ = muN pref (ρ ⋏ κ) / muN pref κ := by
  have hntT := (nontrivial_kappa_iff hK hA h).1 hrep.nontrivial
  obtain ⟨q, hqQ, hqN⟩ := (nontrivial_top_iff hK hA h.ne).1 hntT
  obtain ⟨u₀, p₀, h₀⟩ := exists_isRep hK hA (good_top h.ne) hntT
  have hp₀μ : ∀ χ, InL (↑Q)ᶜ χ → p₀ χ = muN pref χ := fun χ hχ => by
    rw [muN_eq hK hA hqN (not_mem_vars_of_inL hχ hqQ)]
    exact top_rep_agree hK hA hqQ hqN h₀ χ hχ
  intro ρ hρ
  rw [(coeff_kappa hK hA h h₀ hrep).2 ρ hρ, hp₀μ _ (inL_conj.2 ⟨hρ, h.inL⟩), hp₀μ _ h.inL]

/-- Lemma C. -/
theorem coeff_U {q₀ : P} (hq₀ : q₀ ∈ NSet pref) {Q' : Finset P} (hq₀Q : q₀ ∈ Q') {u : Finset P → ℝ}
    {p : Fml P → ℝ} (hrep : IsRep pref ⊤ Q' u p) {q : P} (hq : q ∈ Q') :
    u {q} - u ∅ = |u {q₀} - u ∅| * Uq pref q₀ q := by
  have hQ₂ne : (insert q₀ {q} : Finset P).Nonempty := ⟨q₀, Finset.mem_insert_self _ _⟩
  have hnt₂ : NonTrivial pref (canon ⊤ (insert q₀ {q})) :=
    (nontrivial_top_iff hK hA hQ₂ne).2 ⟨q₀, Finset.mem_insert_self _ _, hq₀⟩
  have h₂ := rep_spec (exists_isRep hK hA (good_top hQ₂ne) hnt₂)
  have hsub : insert q₀ {q} ⊆ Q' := Finset.insert_subset hq₀Q (Finset.singleton_subset_iff.2 hq)
  obtain ⟨a, ha, hab⟩ := coeff_mono hK hA (good_top ⟨q₀, hq₀Q⟩) hQ₂ne hsub h₂ hrep
  have e₀ := hab q₀ (Finset.mem_insert_self _ _)
  have e₁ := hab q (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
  have hne : repU pref ⊤ (insert q₀ {q}) {q₀} - repU pref ⊤ (insert q₀ {q}) ∅ ≠ 0 :=
    (additive_step hK hA (good_top hQ₂ne) h₂ (Finset.mem_insert_self _ _)).2.2 hq₀
  have hne' := abs_ne_zero.2 hne
  unfold Uq
  rw [e₀, e₁, abs_mul, abs_of_pos ha]
  field_simp

theorem Uq_ne_zero_iff {q₀ : P} (hq₀ : q₀ ∈ NSet pref) (q : P) : Uq pref q₀ q ≠ 0 ↔ q ∈ NSet pref := by
  have hQ₂ne : (insert q₀ {q} : Finset P).Nonempty := ⟨q₀, Finset.mem_insert_self _ _⟩
  have hnt₂ : NonTrivial pref (canon ⊤ (insert q₀ {q})) :=
    (nontrivial_top_iff hK hA hQ₂ne).2 ⟨q₀, Finset.mem_insert_self _ _, hq₀⟩
  have h₂ := rep_spec (exists_isRep hK hA (good_top hQ₂ne) hnt₂)
  have hne : repU pref ⊤ (insert q₀ {q}) {q₀} - repU pref ⊤ (insert q₀ {q}) ∅ ≠ 0 :=
    (additive_step hK hA (good_top hQ₂ne) h₂ (Finset.mem_insert_self _ _)).2.2 hq₀
  have hq := (additive_step hK hA (good_top hQ₂ne) h₂
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
  unfold Uq
  rw [div_ne_zero_iff, and_iff_left (abs_ne_zero.2 hne)]
  exact hq

/-- Step 2 (claim): utility differences in a non-trivial `𝒜(κ, Q)` are a positive multiple of
`T ↦ ∑_{q ∈ T} u(q)`. -/
theorem util_eq {q₀ : P} (hq₀ : q₀ ∈ NSet pref) {κ : Fml P} {Q : Finset P} (h : Good κ Q)
    {u : Finset P → ℝ} {p : Fml P → ℝ} (hrep : IsRep pref κ Q u p) :
    ∃ a : ℝ, 0 < a ∧ ∀ T ⊆ Q, u T - u ∅ = a * ∑ q ∈ T, Uq pref q₀ q := by
  have hntT := (nontrivial_kappa_iff hK hA h).1 hrep.nontrivial
  obtain ⟨u₀, p₀, h₀⟩ := exists_isRep hK hA (good_top h.ne) hntT
  obtain ⟨⟨a₀, ha₀, hab₀⟩, -⟩ := coeff_kappa hK hA h h₀ hrep
  have hQpne : (insert q₀ Q).Nonempty := ⟨q₀, Finset.mem_insert_self _ _⟩
  have hntp : NonTrivial pref (canon ⊤ (insert q₀ Q)) :=
    (nontrivial_top_iff hK hA hQpne).2 ⟨q₀, Finset.mem_insert_self _ _, hq₀⟩
  obtain ⟨up, pp, hp⟩ := exists_isRep hK hA (good_top hQpne) hntp
  obtain ⟨a₁, ha₁, hab₁⟩ := coeff_mono hK hA (good_top hQpne) h.ne (Finset.subset_insert _ _) h₀ hp
  have hc : 0 < |up {q₀} - up ∅| :=
    abs_pos.2 ((additive_step hK hA (good_top hQpne) hp (Finset.mem_insert_self _ _)).2.2 hq₀)
  have hU : ∀ q ∈ Q, u₀ {q} - u₀ ∅ = (|up {q₀} - up ∅| / a₁) * Uq pref q₀ q := fun q hq => by
    have := coeff_U hK hA hq₀ (Finset.mem_insert_self _ _) hp (Finset.mem_insert_of_mem hq)
    rw [hab₁ q hq] at this
    field_simp
    linarith
  refine ⟨a₀ * (|up {q₀} - up ∅| / a₁), by positivity, fun T hT => ?_⟩
  rw [hab₀ T hT, additive hK hA (good_top h.ne) h₀ T hT, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q hq => by rw [hU q (hT hq)]; ring

/-- Step 4. -/
theorem suff_rep {q₀ : P} (hq₀ : q₀ ∈ NSet pref) : SEURep pref (Uq pref q₀) (muN pref) := by
  intro 𝒜 _ A hA' B hB
  obtain ⟨κ, Q, -, hg, -, rfl⟩ := exists_canon 𝒜
  obtain ⟨α, hα, rfl⟩ := hA'
  obtain ⟨β, hβ, rfl⟩ := hB
  have hμ := muN_isProbability hK hA
  rw [seu_canon hg hμ _ hα, seu_canon hg hμ _ hβ]
  by_cases hnt : NonTrivial pref (canon κ Q)
  · obtain ⟨u, p, hrep⟩ := exists_isRep hK hA hg hnt
    obtain ⟨a, ha, hu⟩ := util_eq hK hA hq₀ hg hrep
    have hp := rep_prob_eq hK hA hg hrep
    rw [hrep.rep hα hβ]
    have hval : ∀ σ, Adm (↑Q)ᶜ Q σ → Val Q u p σ = u ∅ + a *
        ∑ T ∈ Q.powerset, (∑ q ∈ T, Uq pref q₀ q) * (muN pref (evt Q σ T ⋏ κ) / muN pref κ) := by
      intro σ hσ
      have h1 : ∑ T ∈ Q.powerset, p (evt Q σ T) = 1 := by
        have := hrep.prob.sum_evt inL_top hσ
        rw [hrep.prob.top] at this
        rw [← this]
        exact Finset.sum_congr rfl fun T _ => hrep.prob.congr' (inL_evt hσ)
          (inL_conj.2 ⟨inL_top, inL_evt hσ⟩) fun w _ => by simp
      unfold Val
      rw [Finset.mul_sum, ← mul_one (u ∅), ← h1, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [← hp _ (inL_evt hσ)]
      have := hu T (Finset.mem_powerset.1 hT)
      rw [show u T = u ∅ + a * ∑ q ∈ T, Uq pref q₀ q by linarith]
      ring
    rw [hval α hα, hval β hβ, add_le_add_iff_left, mul_le_mul_iff_of_pos_left ha]
  · have hz : ∀ q ∈ Q, Uq pref q₀ q = 0 := fun q hq => by
      by_contra hne
      exact hnt ((nontrivial_iff hK hA hg).2 ⟨q, hq, (Uq_ne_zero_iff hK hA hq₀ q).1 hne⟩)
    have hzero : ∀ σ : P → Fml P, ∑ T ∈ Q.powerset,
        (∑ q ∈ T, Uq pref q₀ q) * (muN pref (evt Q σ T ⋏ κ) / muN pref κ) = 0 := fun σ =>
      Finset.sum_eq_zero fun T hT => by
        rw [Finset.sum_eq_zero fun q hq => hz q (Finset.mem_powerset.1 hT hq), zero_mul]
    rw [hzero, hzero]
    exact ⟨fun _ => le_rfl, fun _ => pref_of_trivial hA hnt (gen_mem_canon hα) (gen_mem_canon hβ)⟩

/-- **Theorem `thm:seu`, sufficiency.** -/
theorem sufficiency : ∃ (U : P → ℝ) (μ : Fml P → ℝ), {q | U q ≠ 0}.Infinite ∧ IsProbability μ ∧
    FinelyRanged μ ∧ FullSupport μ ∧ SEURep pref U μ := by
  obtain ⟨q₀, hq₀⟩ := (NSet_infinite hK hA).nonempty
  refine ⟨Uq pref q₀, muN pref, ?_, muN_isProbability hK hA, muN_fine hK hA, muN_full hK hA,
    suff_rep hK hA hq₀⟩
  have : {q | Uq pref q₀ q ≠ 0} = NSet pref := Set.ext fun q => Uq_ne_zero_iff hK hA hq₀ q
  rw [this]; exact NSet_infinite hK hA

end


/-! ### Necessity and uniqueness: the representation in canonical form -/

/-- `T ↦ ∑_{q ∈ T} u(q)`. -/
def Ubar (U : P → ℝ) (T : Finset P) : ℝ := ∑ q ∈ T, U q

/-- `μ(· | κ)`. -/
def pcond (μ : Fml P → ℝ) (κ : Fml P) : Fml P → ℝ := fun φ => μ (φ ⋏ κ) / μ κ

section canonRep
variable {U : P → ℝ} {μ : Fml P → ℝ} {κ ψ σ : Fml P} {Q R : Finset P} {V : Set P}

theorem Ubar_empty : Ubar U ∅ = 0 := Finset.sum_empty
theorem Ubar_singleton (q : P) : Ubar U {q} = U q := Finset.sum_singleton _ _

theorem Cn_singleton_iff {a b : Fml P} (h : Cn {a} = Cn {b}) : ∀ w, Sat w a ↔ Sat w b := by
  have h1 : b ∈ Cn {a} := by rw [h]; exact subset_Cn (mem_singleton b)
  have h2 : a ∈ Cn {b} := by rw [← h]; exact subset_Cn (mem_singleton a)
  exact fun w => ⟨fun hw => h1 w (by simpa using hw), fun hw => h2 w (by simpa using hw)⟩

theorem kprob_pcond (hμ : IsProbability μ) (hκ : 0 < μ κ) (V : Set P) : KProb κ V (pcond μ κ) where
  nonneg φ _ := div_nonneg (hμ.nonneg _) hκ.le
  top := by
    change μ (⊤ ⋏ κ) / μ κ = 1
    rw [hμ.congr _ κ fun w => by simp, div_self hκ.ne']
  congr φ ψ _ _ h := by
    change μ (φ ⋏ κ) / μ κ = μ (ψ ⋏ κ) / μ κ
    rw [hμ.congr (φ ⋏ κ) (ψ ⋏ κ) fun w => by
      simp only [sat_iff, sat_conj]
      exact ⟨fun ⟨a, b⟩ => ⟨(h w b).1 a, b⟩, fun ⟨a, b⟩ => ⟨(h w b).2 a, b⟩⟩]
  add φ ψ _ _ h := by
    change μ ((φ ⋎ ψ) ⋏ κ) / μ κ = μ (φ ⋏ κ) / μ κ + μ (ψ ⋏ κ) / μ κ
    rw [← add_div, ← hμ.add (φ ⋏ κ) (ψ ⋏ κ) fun w => by
      simp only [sat_neg, sat_conj]; exact fun ⟨⟨a, b⟩, c, _⟩ => h w b ⟨a, c⟩]
    congr 1
    exact hμ.congr _ _ fun w => by simp; tauto

theorem kprob_top (hμ : IsProbability μ) : KProb (⊤ : Fml P) univ μ where
  nonneg φ _ := hμ.nonneg φ
  top := hμ.top
  congr φ ψ _ _ h := hμ.congr φ ψ fun w => sat_iff.2 (h w trivial)
  add φ ψ _ _ h := hμ.add φ ψ fun w => sat_neg.2 (h w trivial)

theorem kfine_pcond (hμ : IsProbability μ) (hfine : FinelyRanged μ) (hκ : 0 < μ κ) :
    KFine κ (↑Q)ᶜ (pcond μ κ) := by
  have hf : KFine (⊤ : Fml P) univ μ := by
    intro ε hε
    obtain ⟨n, φ, hc, hd, hφε⟩ := hfine ε hε
    refine ⟨n, φ, fun _ => inL_univ, ⟨fun w _ => ?_, fun i j hij w _ => sat_neg.1 (hd i j hij w)⟩, hφε⟩
    obtain ⟨i, -, hi⟩ := sat_bigDisj.1 (hc w); exact ⟨i, hi⟩
  have hf' := hf.restrict (R := Q) (subset_univ _) inL_top (kprob_top hμ)
  rw [← compl_eq_univ_sdiff] at hf'
  intro ε hε
  obtain ⟨n, φ, hφV, ⟨hc, hd⟩, hφε⟩ := hf' (ε * μ κ) (mul_pos hε hκ)
  refine ⟨n, φ, hφV, ⟨fun w _ => hc w trivial, fun i j hij w _ => hd i j hij w trivial⟩, fun i => ?_⟩
  change μ (φ i ⋏ κ) / μ κ < ε
  rw [div_lt_iff₀ hκ]
  exact lt_of_le_of_lt ((kprob_top hμ).mono inL_univ inL_univ fun w _ h => (sat_conj.1 h).1) (hφε i)

/-- The representation of `thm:seu`, read in canonical form. -/
theorem rep_canon (hrep : SEURep pref U μ) (hμ : IsProbability μ) (h : Good κ Q) {α β : P → Fml P}
    (hα : Adm (↑Q)ᶜ Q α) (hβ : Adm (↑Q)ᶜ Q β) :
    pref (canon κ Q) (gen κ Q α) (gen κ Q β) ↔
      Val Q (Ubar U) (pcond μ κ) β ≤ Val Q (Ubar U) (pcond μ κ) α := by
  have := canon_InD h
  rw [hrep (canon κ Q) _ (gen_mem_canon hα) _ (gen_mem_canon hβ), seu_canon h hμ U hα,
    seu_canon h hμ U hβ]
  rfl

theorem pref_of_zero (hrep : SEURep pref U μ) (hμ : IsProbability μ) (h : Good κ Q)
    (hz : ∀ q ∈ Q, U q = 0) {α β : P → Fml P} (hα : Adm (↑Q)ᶜ Q α) (hβ : Adm (↑Q)ᶜ Q β) :
    pref (canon κ Q) (gen κ Q α) (gen κ Q β) := by
  have h0 : ∀ τ : P → Fml P, Val Q (Ubar U) (pcond μ κ) τ = 0 := fun τ =>
    Finset.sum_eq_zero fun T hT => by
      rw [Ubar, Finset.sum_eq_zero fun q hq => hz q (Finset.mem_powerset.1 hT hq), zero_mul]
  rw [rep_canon hrep hμ h hα hβ, h0, h0]

theorem isRep_of (hrep : SEURep pref U μ) (hμ : IsProbability μ) (hfine : FinelyRanged μ)
    (hfull : FullSupport μ) (h : Good κ Q) (hnz : ∃ q ∈ Q, U q ≠ 0) :
    IsRep pref κ Q (Ubar U) (pcond μ κ) := by
  have hκ : 0 < μ κ := hfull κ h.cons
  obtain ⟨q, hq, hUq⟩ := hnz
  refine ⟨⟨{q}, Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 hq), ∅, Finset.empty_mem_powerset _,
    by rwa [Ubar_singleton, Ubar_empty]⟩, kprob_pcond hμ hκ _, kfine_pcond hμ hfine hκ,
    fun σ σ' hσ hσ' => rep_canon hrep hμ h hσ hσ'⟩

theorem nontrivial_iff_U (hrep : SEURep pref U μ) (hμ : IsProbability μ) (hfine : FinelyRanged μ)
    (hfull : FullSupport μ) (h : Good κ Q) : NonTrivial pref (canon κ Q) ↔ ∃ q ∈ Q, U q ≠ 0 := by
  constructor
  · rintro ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, hst⟩
    by_contra hz; push Not at hz
    exact hst.2 (pref_of_zero hrep hμ h hz hβ hα)
  · intro hnz; exact (isRep_of hrep hμ hfine hfull h hnz).nontrivial

theorem events_canon_equiv (h : Good κ Q) (hσ : σ ∈ events (canon κ Q)) :
    ∃ ψ, InL (↑Q)ᶜ ψ ∧ (σ ⇔ ψ) ∈ ctx (canon κ Q) ∧ ∀ w, Sat w κ → (Sat w σ ↔ Sat w ψ) := by
  let w₀ : World P := fun _ => false
  have he : ∀ w, Sat w κ → (Sat w σ ↔ Sat w (substV (↑Q) w₀ σ)) := fun w hw =>
    (sat_substV_of_events h.inL hσ hw w₀).symm
  refine ⟨substV (↑Q) w₀ σ, inL_substV_compl, ?_, he⟩
  rw [ctx_canon]; exact mem_Cn.2 fun w hw => sat_iff.2 (he w (by simpa using hw))

theorem isNull_congr {𝒜 : Set (Set (Fml P))} [DecisionProblem 𝒜] {σ ψ : Fml P}
    (h : (σ ⇔ ψ) ∈ ctx 𝒜) : IsNull pref 𝒜 σ ↔ IsNull pref 𝒜 ψ := by
  constructor
  · intro hn A hA B hB D hD
    rw [← cond_congr hA hD h, ← cond_congr hB hD h]; exact hn A hA B hB D hD
  · intro hn A hA B hB D hD
    rw [cond_congr hA hD h, cond_congr hB hD h]; exact hn A hA B hB D hD

theorem consistent_of_not_neg (_h : Good κ Q) (hc : ∼σ ∉ ctx (canon κ Q))
    (he : ∀ w, Sat w κ → (Sat w σ ↔ Sat w ψ)) : ∃ w, Sat w (κ ⋏ ψ) := by
  by_contra hn; push Not at hn
  apply hc; rw [ctx_canon]
  exact mem_Cn.2 fun w hw => by
    have hk : Sat w κ := by simpa using hw
    exact sat_neg.2 fun hs => hn w (sat_conj.2 ⟨hk, (he w hk).1 hs⟩)

/-- The value of a bet `T₁` on `ψ`, `T₂` off it. -/
theorem KProb.val_bet {p : Fml P → ℝ} (hp : KProb κ V p) (u : Finset P → ℝ) (hψ : InL V ψ)
    {T₁ T₂ : Finset P} (hT₁ : T₁ ⊆ Q) (hT₂ : T₂ ⊆ Q) :
    Val Q u p (mixF ψ (cstF T₁) (cstF T₂)) = u T₂ + (u T₁ - u T₂) * p ψ := by
  rw [hp.val_mixF_cstF u hψ adm_cstF hT₁, Finset.sum_eq_single T₂, hp.evt_cstF (inL_neg.2 hψ) hT₂ hT₂,
    ite_eq_left rfl, hp.neg hψ]
  · ring
  · intro T hT hne; rw [hp.evt_cstF (inL_neg.2 hψ) (Finset.mem_powerset.1 hT) hT₂, ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_powerset.2 hT₂) h

/-- The value of an action with an additive utility. -/
theorem KProb.val_additive {p : Fml P → ℝ} (hp : KProb κ V p) (U : P → ℝ) {σ : P → Fml P}
    (hσ : Adm V Q σ) : Val Q (Ubar U) p σ = ∑ q ∈ Q, U q * p (σ q) := by
  unfold Val Ubar
  have h1 : ∀ T ∈ Q.powerset, (∑ q ∈ T, U q) * p (evt Q σ T) =
      ∑ q ∈ Q, if q ∈ T then U q * p (evt Q σ T) else 0 := fun T hT => by
    rw [Finset.sum_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 (Finset.mem_powerset.1 hT)]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [← hp.sum_evt (hσ q hq) hσ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hL : InL V (σ q ⋏ evt Q σ T) := inL_conj.2 ⟨hσ q hq, inL_evt hσ⟩
  split_ifs with hqT
  · rw [hp.congr' (inL_evt hσ) hL fun w _ => ⟨fun h => sat_conj.2 ⟨(sat_evt.1 h q hq).2 hqT, h⟩,
      fun h => (sat_conj.1 h).2⟩]
  · rw [hp.eq_zero hL fun w _ h => hqT ((sat_evt.1 (sat_conj.1 h).2 q hq).1 (sat_conj.1 h).1), mul_zero]

end canonRep

/-! ### Necessity -/

section necessity
variable {U : P → ℝ} {μ : Fml P → ℝ}
variable (hrep : SEURep pref U μ) (hμ : IsProbability μ) (hfine : FinelyRanged μ) (hfull : FullSupport μ)
include hrep hμ

theorem nec_order : ∀ 𝒜 [InD 𝒜], (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, pref 𝒜 A B ∨ pref 𝒜 B A) ∧
    ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ D ∈ 𝒜, pref 𝒜 A B → pref 𝒜 B D → pref 𝒜 A D := by
  intro 𝒜 _
  refine ⟨fun A hA B hB => ?_, fun A hA B hB D hD h1 h2 => ?_⟩
  · rw [hrep 𝒜 A hA B hB, hrep 𝒜 B hB A hA]; exact le_total _ _
  · rw [hrep 𝒜 A hA B hB] at h1; rw [hrep 𝒜 B hB D hD] at h2; rw [hrep 𝒜 A hA D hD]; linarith

include hfull in
theorem nec_update : ∀ 𝒜 [InD 𝒜], ∀ σ ∈ events 𝒜, ∼σ ∉ ctx 𝒜 → ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ D ∈ 𝒜,
    (pref (learn 𝒜 σ) (A + σ) (B + σ) ↔ pref 𝒜 (A ◃σ▹ D) (B ◃σ▹ D)) := by
  intro 𝒜 _ σ hσ hc A hA B hB D hD
  obtain ⟨κ, Q, -, hg, -, rfl⟩ := exists_canon 𝒜
  obtain ⟨ψ, hψ, hσψ, hσψ'⟩ := events_canon_equiv hg hσ
  have hgψ : Good (κ ⋏ ψ) Q := ⟨hg.ne, inL_conj.2 ⟨hg.inL, hψ⟩, consistent_of_not_neg hg hc hσψ'⟩
  obtain ⟨α, hα, rfl⟩ := hA
  obtain ⟨β, hβ, rfl⟩ := hB
  obtain ⟨δ, hδ, rfl⟩ := hD
  rw [learn_canon hψ hσψ', gen_plus (σ := α) hσψ', gen_plus (σ := β) hσψ',
    cond_congr (gen_mem_canon hα) (gen_mem_canon hδ) hσψ,
    cond_congr (gen_mem_canon hβ) (gen_mem_canon hδ) hσψ, cond_gen, cond_gen,
    rep_canon hrep hμ hgψ hα hβ, rep_canon hrep hμ hg (adm_mixF hψ hα hδ) (adm_mixF hψ hβ hδ)]
  have hκpos : 0 < μ κ := hfull κ hg.cons
  have hκψpos : 0 < μ (κ ⋏ ψ) := hfull _ hgψ.cons
  have hp := kprob_pcond hμ hκpos (↑Q)ᶜ
  rw [hp.val_mixF _ hψ hα hδ, hp.val_mixF _ hψ hβ hδ, add_le_add_iff_right]
  have key : ∀ τ, Adm (↑Q)ᶜ Q τ → ∑ T ∈ Q.powerset, Ubar U T * pcond μ κ (ψ ⋏ evt Q τ T) =
      (μ (κ ⋏ ψ) / μ κ) * Val Q (Ubar U) (pcond μ (κ ⋏ ψ)) τ := by
    intro τ _
    unfold Val; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [pcond]
    rw [hμ.congr ((ψ ⋏ evt Q τ T) ⋏ κ) (evt Q τ T ⋏ (κ ⋏ ψ)) fun w => by simp; tauto]
    have h1 := hκpos.ne'
    have h2 := hκψpos.ne'
    field_simp
  rw [key α hα, key β hβ, mul_le_mul_iff_of_pos_left (div_pos hκψpos hκpos)]

include hfine hfull in
theorem nec_mono : ∀ 𝒜 [InD 𝒜], ∀ σ ∈ events 𝒜, ¬ IsNull pref 𝒜 σ → ∀ x y : Outcome 𝒜, ∀ A ∈ 𝒜,
    (pref 𝒜 (cst 𝒜 x ◃σ▹ A) (cst 𝒜 y ◃σ▹ A) ↔ pref 𝒜 (cst 𝒜 x) (cst 𝒜 y)) := by
  intro 𝒜 _ σ hσ hnull x y A hA
  obtain ⟨κ, Q, -, hg, -, rfl⟩ := exists_canon 𝒜
  obtain ⟨ψ, hψ, hσψ, -⟩ := events_canon_equiv hg hσ
  obtain ⟨α, hα, rfl⟩ := hA
  have hnz : ∃ q ∈ Q, U q ≠ 0 := by
    by_contra hz; push Not at hz
    refine hnull ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩
    rw [cond_congr (gen_mem_canon ha) (gen_mem_canon hd) hσψ,
      cond_congr (gen_mem_canon hb) (gen_mem_canon hd) hσψ, cond_gen, cond_gen]
    exact ⟨pref_of_zero hrep hμ hg hz (adm_mixF hψ ha hd) (adm_mixF hψ hb hd),
      pref_of_zero hrep hμ hg hz (adm_mixF hψ hb hd) (adm_mixF hψ ha hd)⟩
  have hr := isRep_of hrep hμ hfine hfull hg hnz
  rw [isNull_congr hσψ, hr.isNull_iff hψ] at hnull
  have hpos : 0 < pcond μ κ ψ := lt_of_le_of_ne (hr.prob.nonneg ψ hψ) (Ne.symm hnull)
  rw [cst_canon hg, cst_canon hg, cond_congr (gen_mem_canon adm_cstF) (gen_mem_canon hα) hσψ,
    cond_congr (gen_mem_canon adm_cstF) (gen_mem_canon hα) hσψ, cond_gen, cond_gen,
    hr.rep (adm_mixF hψ adm_cstF hα) (adm_mixF hψ adm_cstF hα), hr.rep adm_cstF adm_cstF,
    hr.prob.val_mixF_cstF _ hψ hα (toT_subset x), hr.prob.val_mixF_cstF _ hψ hα (toT_subset y),
    hr.prob.val_cstF _ (toT_subset x), hr.prob.val_cstF _ (toT_subset y), add_le_add_iff_right,
    mul_le_mul_iff_of_pos_right hpos]

include hfine hfull in
theorem nec_lik : ∀ 𝒜 [InD 𝒜], ∀ σ ∈ events 𝒜, ∀ ρ ∈ events 𝒜, ∀ x y x' y' : Outcome 𝒜,
    Strict pref 𝒜 (cst 𝒜 x) (cst 𝒜 y) → Strict pref 𝒜 (cst 𝒜 x') (cst 𝒜 y') →
    (pref 𝒜 (cst 𝒜 x ◃σ▹ cst 𝒜 y) (cst 𝒜 x ◃ρ▹ cst 𝒜 y) ↔
      pref 𝒜 (cst 𝒜 x' ◃σ▹ cst 𝒜 y') (cst 𝒜 x' ◃ρ▹ cst 𝒜 y')) := by
  intro 𝒜 _ σ hσ ρ hρ x y x' y' hxy hxy'
  obtain ⟨κ, Q, -, hg, -, rfl⟩ := exists_canon 𝒜
  obtain ⟨ψ, hψ, hσψ, -⟩ := events_canon_equiv hg hσ
  obtain ⟨ψ', hψ', hρψ, -⟩ := events_canon_equiv hg hρ
  simp only [cst_canon hg] at hxy hxy' ⊢
  have hnz : ∃ q ∈ Q, U q ≠ 0 := by
    by_contra hz; push Not at hz
    exact hxy.2 (pref_of_zero hrep hμ hg hz adm_cstF adm_cstF)
  have hr := isRep_of hrep hμ hfine hfull hg hnz
  have hm : ∀ a : Finset P, gen κ Q (cstF a) ∈ canon κ Q := fun a => gen_mem_canon adm_cstF
  rw [cond_congr (hm (toT _ Q x)) (hm (toT _ Q y)) hσψ, cond_congr (hm (toT _ Q x)) (hm (toT _ Q y)) hρψ,
    cond_congr (hm (toT _ Q x')) (hm (toT _ Q y')) hσψ, cond_congr (hm (toT _ Q x')) (hm (toT _ Q y')) hρψ,
    cond_gen, cond_gen, cond_gen, cond_gen,
    hr.rep (adm_mixF hψ adm_cstF adm_cstF) (adm_mixF hψ' adm_cstF adm_cstF),
    hr.rep (adm_mixF hψ adm_cstF adm_cstF) (adm_mixF hψ' adm_cstF adm_cstF),
    hr.prob.val_bet _ hψ (toT_subset x) (toT_subset y), hr.prob.val_bet _ hψ' (toT_subset x) (toT_subset y),
    hr.prob.val_bet _ hψ (toT_subset x') (toT_subset y'), hr.prob.val_bet _ hψ' (toT_subset x') (toT_subset y'),
    add_le_add_iff_left, add_le_add_iff_left]
  have d1 : 0 < Ubar U (toT _ Q x) - Ubar U (toT _ Q y) := by
    have := hxy.2; rw [hr.pref_cst (toT_subset y) (toT_subset x)] at this; linarith [not_le.1 this]
  have d2 : 0 < Ubar U (toT _ Q x') - Ubar U (toT _ Q y') := by
    have := hxy'.2; rw [hr.pref_cst (toT_subset y') (toT_subset x')] at this; linarith [not_le.1 this]
  rw [mul_le_mul_iff_of_pos_left d1, mul_le_mul_iff_of_pos_left d2]

include hfine hfull in
theorem nec_nontriv (hU : {q | U q ≠ 0}.Infinite) :
    ∀ F : Set P, F.Finite → ∃ 𝒜, ∃ _ : InD 𝒜, NonTrivial pref 𝒜 ∧ Disjoint (outVars 𝒜) F := by
  intro F hF
  obtain ⟨q, hq, hqF⟩ := hU.exists_notMem_finset hF.toFinset
  have hg : Good (⊤ : Fml P) {q} := good_top (singleton_nonempty' q)
  refine ⟨canon ⊤ {q}, canon_InD hg,
    (nontrivial_iff_U hrep hμ hfine hfull hg).2 ⟨q, Finset.mem_singleton_self q, hq⟩, ?_⟩
  rw [outVars_canon hg, Finset.coe_singleton, Set.disjoint_singleton_left]
  simpa using hqF

include hfine hfull in
theorem nec_fine (hK : Kopylov.Theorem31.{u, u}) : ∀ 𝒜 [InD 𝒜], ∀ A ∈ 𝒜, ∀ B ∈ 𝒜,
    Strict pref 𝒜 A B → ∀ x : Outcome 𝒜, ∃ (n : ℕ) (σ : Fin n → Fml P), IsPartition 𝒜 σ ∧
      ∀ i, Strict pref 𝒜 (cst 𝒜 x ◃σ i▹ A) B ∧ Strict pref 𝒜 A (cst 𝒜 x ◃σ i▹ B) := by
  intro 𝒜 _ A hA B hB hst x
  obtain ⟨κ, Q, -, hg, -, rfl⟩ := exists_canon 𝒜
  obtain ⟨α, hα, rfl⟩ := hA
  obtain ⟨β, hβ, rfl⟩ := hB
  have hnz : ∃ q ∈ Q, U q ≠ 0 := by
    by_contra hz; push Not at hz
    exact hst.2 (pref_of_zero hrep hμ hg hz hβ hα)
  have hr := isRep_of hrep hμ hfine hfull hg hnz
  obtain ⟨n₁, pr₁, f₁, r₁⟩ := hr.toK
  have hax := (hK (KS κ) (KX Q) (KR κ (↑Q)ᶜ) (kpref pref κ Q (↑Q)ᶜ) isAlgebra_KR).1.2
    ⟨_, _, n₁, pr₁, f₁, r₁⟩
  have hstK : Kopylov.Strict (kpref pref κ Q (↑Q)ᶜ) (gact κ Q α) (gact κ Q β) := by
    unfold Kopylov.Strict; rw [kpref_eq rfl rfl hα hβ, kpref_eq rfl rfl hβ hα]; exact hst
  let xT : KX Q := ⟨toT _ Q x, Finset.mem_powerset.2 (toT_subset x)⟩
  obtain ⟨n, E, ⟨hER, hEd, hEc⟩, hE⟩ := hax.fine xT _ _ (isAct_gact hα) (isAct_gact hβ) hstK
  choose ψ hψL hψE using hER
  refine ⟨n, ψ, ⟨fun i => inL_mem_events (hψL i), ?_, fun i j hij => ?_⟩, fun i => ?_⟩
  · rw [ctx_canon]
    refine mem_Cn.2 fun w hw => ?_
    have hw' : Sat w κ := by simpa using hw
    obtain ⟨i, hi⟩ := hEc ⟨w, hw'⟩
    rw [hψE i] at hi
    exact sat_bigDisj.2 ⟨i, Finset.mem_univ _, hi⟩
  · rw [ctx_canon]
    refine mem_Cn.2 fun w hw => sat_neg.2 fun h12 => ?_
    have hw' : Sat w κ := by simpa using hw
    have := hEd i j hij; rw [hψE i, hψE j] at this
    exact Set.disjoint_left.1 this (show (⟨w, hw'⟩ : KS κ) ∈ sem κ (ψ i) from (sat_conj.1 h12).1)
      (sat_conj.1 h12).2
  · obtain ⟨h1, h2⟩ := hE i
    rw [hψE i] at h1 h2
    unfold Kopylov.Strict at h1 h2
    rw [cst_canon hg, cond_gen, cond_gen]
    unfold Strict
    rw [kpref_eq (mix_eq (const_gact xT) rfl) rfl (adm_mixF (hψL i) adm_cstF hα) hβ,
      kpref_eq rfl (mix_eq (const_gact xT) rfl) hβ (adm_mixF (hψL i) adm_cstF hα)] at h1
    rw [kpref_eq rfl (mix_eq (const_gact xT) rfl) hα (adm_mixF (hψL i) adm_cstF hβ),
      kpref_eq (mix_eq (const_gact xT) rfl) rfl (adm_mixF (hψL i) adm_cstF hβ) hα] at h2
    exact ⟨h1, h2⟩

include hfull in
theorem nec_sep : ∀ 𝒜 ℬ 𝒞 [InD 𝒜] [InD ℬ] [InD 𝒞], ctx ℬ = ctx 𝒜 → ctx 𝒞 = ctx 𝒜 →
    Disjoint (outVars 𝒜) (outVars ℬ) → outVars 𝒞 = outVars 𝒜 ∪ outVars ℬ →
    ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ D ∈ ℬ, AxIn (outVars ℬ)ᶜ A → AxIn (outVars ℬ)ᶜ B →
      AxIn (outVars 𝒜)ᶜ D → (pref 𝒜 A B ↔ pref 𝒞 (A + D) (B + D)) := by
  intro 𝒜 ℬ 𝒞 _ _ _ hcB hcC hdis hO A hA B hB D hD hAx hBx hDx
  obtain ⟨κ₁, Q, hQ, hg₁, hctx₁, rfl⟩ := exists_canon 𝒜
  obtain ⟨κ₂, R, hR, hg₂, hctx₂, rfl⟩ := exists_canon ℬ
  obtain ⟨κ, Q', hQ', hg, hctx, rfl⟩ := exists_canon 𝒞
  have hQ'eq : Q' = Q ∪ R := Finset.coe_injective (by rw [hQ', hO, ← hQ, ← hR, Finset.coe_union])
  subst hQ'eq
  have hQR : Disjoint Q R := Finset.disjoint_coe.1 (by rw [hQ, hR]; exact hdis)
  have hk₁ : ∀ w, Sat w κ₁ ↔ Sat w κ := Cn_singleton_iff (hctx₁.symm.trans (hcC.symm.trans hctx))
  have hk₂ : ∀ w, Sat w κ₂ ↔ Sat w κ :=
    Cn_singleton_iff (hctx₂.symm.trans (hcB.trans (hcC.symm.trans hctx)))
  have hgQ : Good κ Q := hg.mono hg₁.ne Finset.subset_union_left
  have hgR : Good κ R := hg.mono hg₂.ne Finset.subset_union_right
  rw [← hR] at hAx hBx
  rw [← hQ] at hDx
  rw [canon_congr_kappa hk₁] at hA hB ⊢
  rw [canon_congr_kappa hk₂] at hD
  obtain ⟨σA, hσA, rfl⟩ := hA
  obtain ⟨σB, hσB, rfl⟩ := hB
  obtain ⟨ρ, hρ, rfl⟩ := hD
  obtain ⟨hσA', eA⟩ := gen_eq_of_axIn hQR hgQ.inL hσA hAx (fun _ => false)
  obtain ⟨hσB', eB⟩ := gen_eq_of_axIn hQR hgQ.inL hσB hBx (fun _ => false)
  obtain ⟨hρ', eD⟩ := gen_eq_of_axIn hQR.symm hgR.inL hρ hDx (fun _ => false)
  rw [Finset.union_comm] at hρ'
  rw [eA, eB, eD, gen_add_gen hQR, gen_add_gen hQR,
    rep_canon hrep hμ hgQ (hσA'.mono compl_union_subset_left) (hσB'.mono compl_union_subset_left),
    rep_canon hrep hμ hg (adm_merge hσA' hρ') (adm_merge hσB' hρ')]
  have hp := kprob_pcond hμ (hfull κ hg.cons) (↑(Q ∪ R))ᶜ
  have hpQ := kprob_pcond hμ (hfull κ hg.cons) (↑Q)ᶜ
  rw [hpQ.val_additive U (hσA'.mono compl_union_subset_left), hpQ.val_additive U (hσB'.mono compl_union_subset_left),
    hp.val_additive U (adm_merge hσA' hρ'), hp.val_additive U (adm_merge hσB' hρ'),
    Finset.sum_union hQR, Finset.sum_union hQR]
  have hmQ : ∀ (s : P → Fml P), ∑ q ∈ Q, U q * pcond μ κ (merge Q s (fun r => substV (↑Q) (fun _ => false) (ρ r)) q) =
      ∑ q ∈ Q, U q * pcond μ κ (s q) := fun s =>
    Finset.sum_congr rfl fun q hq => by simp [merge, hq]
  have hmR : ∀ (s : P → Fml P), ∑ r ∈ R, U r * pcond μ κ (merge Q s (fun r => substV (↑Q) (fun _ => false) (ρ r)) r) =
      ∑ r ∈ R, U r * pcond μ κ (substV (↑Q) (fun _ => false) (ρ r)) := fun s =>
    Finset.sum_congr rfl fun r hr => by
      have : r ∉ Q := fun h => Finset.disjoint_left.1 hQR h hr
      simp [merge, this]
  rw [hmQ, hmQ, hmR, hmR, add_le_add_iff_right]

include hfine hfull in
theorem nec_full : ∀ 𝒜 [InD 𝒜], NonTrivial pref 𝒜 → ∀ σ ∈ events 𝒜, ∼σ ∉ ctx 𝒜 → ¬ IsNull pref 𝒜 σ := by
  intro 𝒜 _ hnt σ hσ hc
  obtain ⟨κ, Q, -, hg, -, rfl⟩ := exists_canon 𝒜
  obtain ⟨ψ, hψ, hσψ, hσψ'⟩ := events_canon_equiv hg hσ
  have hr := isRep_of hrep hμ hfine hfull hg ((nontrivial_iff_U hrep hμ hfine hfull hg).1 hnt)
  rw [isNull_congr hσψ, hr.isNull_iff hψ]
  obtain ⟨w, hw⟩ := consistent_of_not_neg hg hc hσψ'
  have h1 : 0 < μ (ψ ⋏ κ) := hfull _ ⟨w, sat_conj.2 ⟨(sat_conj.1 hw).2, (sat_conj.1 hw).1⟩⟩
  exact (div_pos h1 (hfull κ hg.cons)).ne'

include hfine hfull in
/-- **Theorem `thm:seu`, necessity.** -/
theorem necessity (hK : Kopylov.Theorem31.{u, u}) (hU : {q | U q ≠ 0}.Infinite) : SEUAxioms pref where
  order := nec_order hrep hμ
  update := nec_update hrep hμ hfull
  mono := nec_mono hrep hμ hfine hfull
  lik := nec_lik hrep hμ hfine hfull
  nontriv := nec_nontriv hrep hμ hfine hfull hU
  fine := nec_fine hrep hμ hfine hfull hK
  sep := nec_sep hrep hμ hfull
  full := nec_full hrep hμ hfine hfull

end necessity


/-! ## Theorem 3 (`thm:seu`) -/

/-- **Theorem 3** (`thm:seu`, Subjective expected utility), with Kopylov's Theorem 3.1 as a
hypothesis: the family `{≿_𝒜}_{𝒜 ∈ 𝔇}` satisfies P1–P8 iff it is represented by subjective expected
utility with a utility `u : P → ℝ`, non-zero at infinitely many variables, and a finely ranged
probability `μ` on `L` with full support. -/
theorem seu (hK : Kopylov.Theorem31.{u, u})
    (pref : Set (Set (Fml P)) → Set (Fml P) → Set (Fml P) → Prop) :
    SEUAxioms pref ↔ ∃ (U : P → ℝ) (μ : Fml P → ℝ), {q | U q ≠ 0}.Infinite ∧ IsProbability μ ∧
      FinelyRanged μ ∧ FullSupport μ ∧ SEURep pref U μ :=
  ⟨fun hA => sufficiency hK hA,
    fun ⟨_, _, hU, hμ, hfine, hfull, hrep⟩ => necessity hrep hμ hfine hfull hK hU⟩

/-- **Theorem 3** (`thm:seu`), uniqueness: `μ` is unique and `u` is unique up to multiplication by
a positive constant. -/
theorem seu_unique (hK : Kopylov.Theorem31.{u, u})
    {pref : Set (Set (Fml P)) → Set (Fml P) → Set (Fml P) → Prop} {U U' : P → ℝ} {μ μ' : Fml P → ℝ}
    (hU : {q | U q ≠ 0}.Infinite) (hμ : IsProbability μ) (hfine : FinelyRanged μ)
    (hfull : FullSupport μ) (hrep : SEURep pref U μ)
    (hμ' : IsProbability μ') (hfine' : FinelyRanged μ') (hfull' : FullSupport μ')
    (hrep' : SEURep pref U' μ') :
    μ' = μ ∧ ∃ a : ℝ, 0 < a ∧ ∀ q, U' q = a * U q := by
  have hUq : ∀ q, U q ≠ 0 → U' q ≠ 0 := fun q hq => by
    have hg : Good (⊤ : Fml P) {q} := good_top (singleton_nonempty' q)
    obtain ⟨r, hr, hr'⟩ := (nontrivial_iff_U hrep' hμ' hfine' hfull' hg).1
      ((nontrivial_iff_U hrep hμ hfine hfull hg).2 ⟨q, Finset.mem_singleton_self q, hq⟩)
    rw [Finset.mem_singleton] at hr; subst hr; exact hr'
  have pcond_top : ∀ ν : Fml P → ℝ, IsProbability ν → pcond ν ⊤ = ν := fun ν hν => funext fun φ => by
    simp only [pcond]; rw [hν.top, div_one]; exact hν.congr _ _ fun w => by simp
  have hμeq : μ' = μ := by
    funext φ
    obtain ⟨q, hq, hqφ⟩ := hU.exists_notMem_finset (vars φ)
    have hg : Good (⊤ : Fml P) {q} := good_top (singleton_nonempty' q)
    have h₁ := isRep_of hrep hμ hfine hfull hg ⟨q, Finset.mem_singleton_self q, hq⟩
    have h₂ := isRep_of hrep' hμ' hfine' hfull' hg ⟨q, Finset.mem_singleton_self q, hUq q hq⟩
    have := (IsRep.unique' hK h₁ h₂).1 φ (inL_of_not_mem_vars fun x hx => by
      rw [Finset.mem_singleton] at hx; subst hx; exact hqφ)
    rwa [pcond_top μ' hμ', pcond_top μ hμ] at this
  refine ⟨hμeq, ?_⟩
  obtain ⟨q₀, hq₀⟩ := hU.nonempty
  have hq₀n : U q₀ ≠ 0 := hq₀
  have hq₀' := hUq q₀ hq₀n
  refine ⟨U' q₀ / U q₀, ?_, fun q => ?_⟩
  · have hg : Good (⊤ : Fml P) {q₀} := good_top (singleton_nonempty' q₀)
    have h₁ := isRep_of hrep hμ hfine hfull hg ⟨q₀, Finset.mem_singleton_self q₀, hq₀n⟩
    have h₂ := isRep_of hrep' hμ' hfine' hfull' hg ⟨q₀, Finset.mem_singleton_self q₀, hq₀'⟩
    obtain ⟨-, a, b, ha, hab⟩ := IsRep.unique' hK h₁ h₂
    have e0 := hab ∅ (Finset.empty_subset _)
    have e1 := hab {q₀} subset_rfl
    rw [Ubar_empty, Ubar_empty] at e0
    rw [Ubar_singleton, Ubar_singleton] at e1
    have hb : b = 0 := by linarith
    rw [hb, add_zero] at e1
    rw [e1, mul_div_assoc, div_self hq₀n, mul_one]; exact ha
  · by_cases hqq : q = q₀
    · subst hqq; field_simp
    have hQ : (insert q₀ {q} : Finset P).Nonempty := ⟨q₀, Finset.mem_insert_self _ _⟩
    have hg := good_top (P := P) hQ
    have h₁ := isRep_of hrep hμ hfine hfull hg ⟨q₀, Finset.mem_insert_self _ _, hq₀n⟩
    have h₂ := isRep_of hrep' hμ' hfine' hfull' hg ⟨q₀, Finset.mem_insert_self _ _, hq₀'⟩
    obtain ⟨-, a, b, ha, hab⟩ := IsRep.unique' hK h₁ h₂
    have e0 := hab ∅ (Finset.empty_subset _)
    have e1 := hab {q₀} (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
    have e2 := hab {q} (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))
    rw [Ubar_empty, Ubar_empty] at e0
    rw [Ubar_singleton, Ubar_singleton] at e1 e2
    have hb : b = 0 := by linarith
    rw [hb, add_zero] at e1 e2
    rw [e2, e1]; field_simp

end PureSyntax
