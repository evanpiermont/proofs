import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Clopen
import Mathlib.Tactic.Tauto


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
* Lemma `algebra` is proved from `Mod(A_φB) = (Mod A ∩ Mod φ) ∪ (Mod B \ Mod φ)` (via (M1)–(M2)).
* Lemma `stone` (b), (c) are proved from the states `ω_w = {σ ∈ Σ : w ⊨ σ}` given by models
  `w` of the context (`worldState`), plus compactness, instead of being cited.
* `f_A(ω)` is defined as the unique `x` with `τ_x ∈ A + ω`, so Lemma `eventmap` (a) and the
  uniqueness of `σ_A(φ)` up to `≡_𝒜` are not needed.
* Injectivity uses `A = ⋂_ω (A + ω)` (`mem_iff_forall_state`) and Lemma `acts` (b), so the
  expansion `φ ↔ ⋁_x (φ[x] ∧ τ_x)` of Lemma `normal` is not needed.
* Lemma `paste` uses only the uniqueness clause of representation.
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
