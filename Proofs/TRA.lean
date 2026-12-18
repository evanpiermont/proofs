import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.WithBot
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.PrimeSeparator

/-!
# Lean formalization of *Do You Know What I Mean?*

Single-file version. Sections follow the paper:
1. Sections 3–4: `⇒⋆` and I1–I4, tuples of translation operators, C1–C2 and translations,
   Lemma 1, Proposition 1
2. Theorem 2
3. Section 5: joint state-spaces and semantic translations (Definitions 1–2), Proposition 3,
   I5 and C3, Lemmas 2–3, Theorem 4
4. Section 6: Proposition 5 (common language)
5. Appendix: Definition 5, Lemmas 4–6, Proposition 6
6. Axiom audit (`#print axioms`)

Conventions.
* By Remark 1 a language is represented by its Lindenbaum–Tarski algebra, a Boolean algebra.
  `α` is `LL₁`, `β` is `LL₂`; `⇒ᵢ` is `≤`, `tᵢ = ⊤`, `fᵢ = ⊥`.
* The `∗`-augmentation `LSᵢ = LLᵢ ∪ {∗}` is `WithTop α`: `∗ = ⊤` lies strictly above
  `tᵢ = ↑⊤`, so `λ ⊔ ∗ = ∗` and `λ ⊓ ∗ = λ`; `⊥ : WithTop α` is `fᵢ`.
* Every postulate is stated in the paper "for `i, j ∈ {1,2}`, `i ≠ j`". We state the
  instance `(i, j) = (1, 2)` once and get `(2, 1)` by applying it to swapped data
  (`TransOps.swap`, `swapRel`, `Prefs.swap`).
-/

set_option linter.style.whitespace false
set_option linter.style.longLine false

open Sum

set_option linter.unusedSectionVars false

universe u


/-! # Sections 3–4: cross-language implication, translation operators, Lemma 1, Proposition 1 -/

section Basic
variable {α β : Type*}

/-! ### Cross-language implication (Section 3) -/

/-- A binary relation on `LS₁ ∪ LS₂`; the primitive `⇒⋆`. -/
abbrev XRel (α β : Type*) := WithTop α ⊕ WithTop β → WithTop α ⊕ WithTop β → Prop

/-- Relabel the agents `1 ↔ 2`. -/
def swapRel (R : XRel α β) : XRel β α := fun x y => R x.swap y.swap

@[simp] lemma swapRel_swapRel (R : XRel α β) : swapRel (swapRel R) = R := by
  funext x y; simp [swapRel]

variable [BooleanAlgebra α] [BooleanAlgebra β]

/-- Postulates I1–I4 for `(i, j) = (1, 2)`.

Note on I4: the paper takes `H ⊆ LLⱼ`. If `⋀H` is computed in `LLⱼ`, then `H = ∅` gives
`⋀H = tⱼ` and I4(i) forces `λ ⇒⋆ tⱼ` for every `λ` (contradicting `λ_plat ⇏⋆ t₂` in the
platypus example, and Theorem 2). We compute meets and joins in `LSⱼ`, where `⋀∅ = ∗`, as the
sentence after I4 suggests. For `λ ∈ LLᵢ` and `H ⊆ LLⱼ` this is the paper's I4; the extra
cases (`λ = ∗` or `∗ ∈ H`) follow from I1–I3. -/
structure Postulates (R : XRel α β) : Prop where
  /-- I1 (Extensibility). -/
  ext : ∀ x x' : WithTop α, R (inl x) (inl x') ↔ x ≤ x'
  /-- I2 (Transitivity). -/
  trans : ∀ {x y z}, R x y → R y z → R x z
  /-- I3 (Bound consistency): `fᵢ ⇒⋆ fⱼ`. -/
  bot : R (inl ⊥) (inr ⊥)
  /-- I3 (Bound consistency): `∗ᵢ ⇒⋆ ∗ⱼ`. -/
  top : R (inl ⊤) (inr ⊤)
  /-- I4 (i) (Connective consistency). -/
  inf : ∀ x (H : Set (WithTop β)) m, IsGLB H m → (∀ y ∈ H, R (inl x) (inr y)) → R (inl x) (inr m)
  /-- I4 (ii) (Connective consistency). -/
  sup : ∀ x (H : Set (WithTop β)) m, IsLUB H m → (∀ y ∈ H, R (inr y) (inl x)) → R (inr m) (inl x)

/-- `⇒⋆` satisfies I1–I4 (both instances `(1,2)` and `(2,1)`). -/
def CrossImp (R : XRel α β) : Prop := Postulates R ∧ Postulates (swapRel R)

lemma CrossImp.swap {R : XRel α β} (h : CrossImp R) : CrossImp (swapRel R) :=
  ⟨h.2, by simpa using h.1⟩

/-- I1 for language `2`. -/
lemma CrossImp.ext₂ {R : XRel α β} (h : CrossImp R) (y y' : WithTop β) :
    R (inr y) (inr y') ↔ y ≤ y' := h.2.ext y y'

/-- `∗` implies only `∗` (from I1–I3). -/
lemma CrossImp.not_top_coe {R : XRel α β} (h : CrossImp R) (a : α) : ¬ R (inl ⊤) (inl a) :=
  fun hr => WithTop.not_top_le_coe a ((h.1.ext _ _).1 hr)

lemma CrossImp.not_top_coe' {R : XRel α β} (h : CrossImp R) (b : β) : ¬ R (inl ⊤) (inr b) :=
  fun hr => WithTop.not_top_le_coe b ((h.ext₂ _ _).1 (h.1.trans h.2.top hr))

/-! ### Translation operators (Section 4) -/

/-- A tuple `T = ⟨T⁻₁₂, T⁺₁₂, T⁻₂₁, T⁺₂₁⟩` of translation operators; it is a (syntactic)
translation when it satisfies C1–C2 (`IsTranslation`). -/
structure TransOps (α β : Type*) where
  /-- inner translation `T⁻₁₂` -/
  inn : WithTop α → WithTop β
  /-- outer translation `T⁺₁₂` -/
  out : WithTop α → WithTop β
  /-- inner translation `T⁻₂₁` -/
  inn' : WithTop β → WithTop α
  /-- outer translation `T⁺₂₁` -/
  out' : WithTop β → WithTop α

namespace TransOps

/-- Relabel the agents `1 ↔ 2`. -/
def swap (T : TransOps α β) : TransOps β α := ⟨T.inn', T.out', T.inn, T.out⟩

@[simp] lemma swap_swap (T : TransOps α β) : T.swap.swap = T := rfl

/-- C1 and C2 for `(i, j) = (1, 2)` (the hypotheses of Proposition 1). -/
structure GalApprox (T : TransOps α β) : Prop where
  /-- C1 (Galois): `η ⇒ⱼ T⁻ᵢⱼ λ ↔ T⁺ⱼᵢ η ⇒ᵢ λ`, i.e. `(T⁺ⱼᵢ, T⁻ᵢⱼ)` is a Galois connection. -/
  galois : GaloisConnection T.out' T.inn
  /-- C2 (Approximation). -/
  approx : ∀ x, T.inn x ≤ T.out x

/-- `T` is a (syntactic) translation: C1–C2 hold for `(1,2)` and `(2,1)`. -/
def IsTranslation (T : TransOps α β) : Prop := T.GalApprox ∧ T.swap.GalApprox

lemma IsTranslation.swap {T : TransOps α β} (h : T.IsTranslation) : T.swap.IsTranslation := ⟨h.2, h.1⟩

variable {T : TransOps α β}

/-! #### Lemma 1 and Proposition 1 -/

/-- Lemma 1 (i): `λ ⇒ᵢ T⁻ⱼᵢ (T⁺ᵢⱼ λ)` (reflexivity, then C1 for `(j,i)`). -/
lemma lemma1_i (h' : T.swap.GalApprox) (x : WithTop α) : x ≤ T.inn' (T.out x) :=
  (h'.galois _ _).1 le_rfl

/-- Lemma 1 (ii): `T⁺ⱼᵢ (T⁻ᵢⱼ λ) ⇒ᵢ λ` (reflexivity, then C1 for `(i,j)`). -/
lemma lemma1_ii (h : T.GalApprox) (x : WithTop α) : T.out' (T.inn x) ≤ x :=
  (h.galois _ _).2 le_rfl

/- Proposition 1. C1 says that `T⁻ᵢⱼ` is the upper and `T⁺ⱼᵢ` the lower adjoint of a Galois
connection, so T3–T5 and half of T1 are standard facts about Galois connections
(Davey–Priestley, Ch. 7); the paper's proofs are exactly the standard ones. C2 gives the
other half of T1, and T2 follows from Lemma 1 (ii). -/

/-- Prop. 1, T1 for `T⁺ᵢⱼ`, first half: `T⁺ᵢⱼ fᵢ = fⱼ`. -/
lemma out_bot (h' : T.swap.GalApprox) : T.out ⊥ = ⊥ := h'.galois.l_bot

/-- Prop. 1, T1 for `T⁻ᵢⱼ`, second half: `T⁻ᵢⱼ ∗ = ∗`. -/
lemma inn_top (h : T.GalApprox) : T.inn ⊤ = ⊤ := h.galois.u_top

/-- Prop. 1, T1 for `T⁻ᵢⱼ`: `T⁻ᵢⱼ fᵢ = fⱼ` (C2 and `T⁺ᵢⱼ fᵢ = fⱼ`). -/
lemma inn_bot (h : T.GalApprox) (h' : T.swap.GalApprox) : T.inn ⊥ = ⊥ :=
  le_bot_iff.1 (out_bot h' ▸ h.approx ⊥)

/-- Prop. 1, T1 for `T⁺ᵢⱼ`: `T⁺ᵢⱼ ∗ = ∗` (C2 and `T⁻ᵢⱼ ∗ = ∗`). -/
lemma out_top (h : T.GalApprox) : T.out ⊤ = ⊤ :=
  top_le_iff.1 (inn_top h ▸ h.approx ⊤)

/-- Prop. 1, T2 for `T⁻ᵢⱼ` (concreteness): `T⁻ᵢⱼ λ = ∗ → λ = ∗`, by Lemma 1 (ii). -/
lemma inn_eq_top (h : T.GalApprox) (h' : T.swap.GalApprox) {x : WithTop α}
    (hx : T.inn x = ⊤) : x = ⊤ := by
  have := lemma1_ii h x
  rwa [hx, show T.out' ⊤ = ⊤ from out_top h', top_le_iff] at this

/-- Prop. 1, T3 (preserves implication). -/
lemma inn_mono (h : T.GalApprox) : Monotone T.inn := h.galois.monotone_u
lemma out_mono (h' : T.swap.GalApprox) : Monotone T.out := h'.galois.monotone_l

/-- Prop. 1, T4 for `T⁻ᵢⱼ` (in fact `T⁻ᵢⱼ` preserves all existing meets). -/
lemma inn_inf (h : T.GalApprox) (x x' : WithTop α) : T.inn (x ⊓ x') = T.inn x ⊓ T.inn x' :=
  h.galois.u_inf

/-- Prop. 1, T5 for `T⁺ᵢⱼ` (in fact `T⁺ᵢⱼ` preserves all existing joins). -/
lemma out_sup (h' : T.swap.GalApprox) (x x' : WithTop α) : T.out (x ⊔ x') = T.out x ⊔ T.out x' :=
  h'.galois.l_sup

/-- **Proposition 1** (i): under C1–C2, `T⁻₁₂` satisfies T1–T4. (Apply to `T.swap` for `T⁻₂₁`.) -/
theorem prop1_i (h : T.GalApprox) (h' : T.swap.GalApprox) :
    (T.inn ⊥ = ⊥ ∧ T.inn ⊤ = ⊤) ∧ (∀ x, T.inn x = ⊤ → x = ⊤) ∧ Monotone T.inn ∧
      ∀ x x', T.inn (x ⊓ x') = T.inn x ⊓ T.inn x' :=
  ⟨⟨inn_bot h h', inn_top h⟩, fun _ => inn_eq_top h h', inn_mono h, inn_inf h⟩

/-- **Proposition 1** (ii): under C1–C2, `T⁺₁₂` satisfies T1, T3, T5. -/
theorem prop1_ii (h : T.GalApprox) (h' : T.swap.GalApprox) :
    (T.out ⊥ = ⊥ ∧ T.out ⊤ = ⊤) ∧ Monotone T.out ∧ ∀ x x', T.out (x ⊔ x') = T.out x ⊔ T.out x' :=
  ⟨⟨out_bot h', out_top h⟩, out_mono h', out_sup h'⟩

end TransOps

end Basic


/-! # Theorem 2: translations ↔ cross-language implications -/

section Theorem2
variable {α β : Type*} [BooleanAlgebra α] [BooleanAlgebra β]

namespace TransOps

variable {T : TransOps α β} {R : XRel α β}

/-- `(⋆⁻)` and `(⋆⁺)` for `(i,j) = (1,2)`: `η ⇒⋆ λ ↔ η ⇒ⱼ T⁻ᵢⱼ λ` and `λ ⇒⋆ η ↔ T⁺ᵢⱼ λ ⇒ⱼ η`.

The paper states these only for `λ ∈ LLᵢ`, `η ∈ LLⱼ`, but its proof of `(2) ⇒ (1)` uses
them on `LS` (e.g. C1 is required for `λ = ∗`). With `(⋆)` restricted to `LL` the
implication `(2) ⇒ (1)` fails: nothing then forces `T⁻ᵢⱼ ∗ = ∗`, which C1 does force.
We state them on `LS`. -/
structure Represents (R : XRel α β) (T : TransOps α β) : Prop where
  /-- `(⋆⁻)` -/
  inner : ∀ x y, R (inr y) (inl x) ↔ y ≤ T.inn x
  /-- `(⋆⁺)` -/
  outer : ∀ x y, R (inl x) (inr y) ↔ T.out x ≤ y

/-- `(⋆⁻)` and `(⋆⁺)` for both `(1,2)` and `(2,1)`. -/
def Rep (R : XRel α β) (T : TransOps α β) : Prop :=
  Represents R T ∧ Represents (swapRel R) T.swap

lemma Rep.swap (h : Rep R T) : Rep (swapRel R) T.swap := ⟨h.2, by simpa using h.1⟩

/-! ### `(2) ⇒ (1)` -/

/-- `T⁻ᵢⱼ λ ≠ ∗` for `λ ∈ LLᵢ` (from `(⋆⁻)` and I1–I3). -/
lemma Rep.inn_coe_ne_top (hR : CrossImp R) (h : Rep R T) (a : α) : T.inn a ≠ ⊤ := fun ht =>
  hR.not_top_coe a (hR.1.trans hR.1.top ((h.1.inner _ _).2 ht.ge))

/-- Theorem 2, `(2) ⇒ (1)`, for the direction `1 → 2`. -/
lemma galApprox_of_rep (hR : CrossImp R) (h : Rep R T) : T.GalApprox := by
  -- C1: `(⋆⁻)` for `(i,j)` and `(⋆⁺)` for `(j,i)` describe the same relation `η ⇒⋆ λ`.
  have galois : GaloisConnection T.out' T.inn := fun y x =>
    (h.2.outer y x).symm.trans (h.1.inner x y)
  refine ⟨galois, fun x => ?_⟩
  -- C2: `T⁻λ ⇒⋆ λ ⇒⋆ T⁺λ`, then I2 and I1.
  exact (hR.ext₂ _ _).1 (hR.1.trans ((h.1.inner x _).2 le_rfl) ((h.1.outer x _).2 le_rfl))

/-! ### `(1) ⇒ (2)` -/

/-- The relation defined from `T` in the proof of `(1) ⇒ (2)`: `≤` within languages,
`(⋆⁺)` from `1` to `2` and `(⋆⁻)` from `2` to `1`. -/
def toRel (T : TransOps α β) : XRel α β
  | inl x, inl x' => x ≤ x'
  | inr y, inr y' => y ≤ y'
  | inl x, inr y => T.out x ≤ y
  | inr y, inl x => y ≤ T.inn x

/-- "That `⇒⋆` is well defined is precisely the content of C1": the relation built from
`T.swap` is the relabelled one. -/
lemma swapRel_toRel (h : T.IsTranslation) : swapRel T.toRel = T.swap.toRel := by
  funext x y
  cases x <;> cases y <;> simp only [swapRel, Sum.swap_inl, Sum.swap_inr, toRel, swap]
  · exact propext (h.1.galois _ _).symm
  · exact propext (h.2.galois _ _)

lemma postulates_toRel (h : T.IsTranslation) : Postulates T.toRel where
  ext _ _ := Iff.rfl
  -- I2: the eight cases (the paper lists three; the others are their mirror images).
  trans := by
    have g₁ := h.1.galois; have g₂ := h.2.galois
    rintro (x | y) (x' | y') (x'' | y'') h₁ h₂ <;> simp only [toRel] at *
    · exact h₁.trans h₂
    · exact (out_mono h.2 h₁).trans h₂
    · -- `λᵢ ⇒⋆ ηⱼ ⇒⋆ ιᵢ`: `λ ⇒ᵢ T⁻ⱼᵢ η ⇒ᵢ T⁺ⱼᵢ η ⇒ᵢ ι`.
      exact ((g₂ _ _).1 h₁).trans ((h.2.approx _).trans ((g₁ _ _).2 h₂))
    · exact h₁.trans h₂
    · exact h₁.trans (inn_mono h.1 h₂)
    · -- `λⱼ ⇒⋆ ηᵢ ⇒⋆ ιⱼ`: `λ ⇒ⱼ T⁻ᵢⱼ η ⇒ⱼ T⁺ᵢⱼ η ⇒ⱼ ι` (C2).
      exact h₁.trans ((h.1.approx _).trans h₂)
    · exact h₁.trans h₂
    · exact h₁.trans h₂
  bot := (out_bot h.2).le
  top := le_top
  -- I4: immediate from the definition of meets/joins (the paper does the binary case).
  inf _ _ _ hm hH := hm.2 fun y hy => hH y hy
  sup _ _ _ hm hH := hm.2 fun y hy => hH y hy

lemma rep_toRel (h : T.IsTranslation) : Rep T.toRel T :=
  ⟨⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩,
    by rw [swapRel_toRel h]; exact ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩⟩

lemma crossImp_toRel (h : T.IsTranslation) : CrossImp T.toRel :=
  ⟨postulates_toRel h, by rw [swapRel_toRel h]; exact postulates_toRel h.swap⟩

/-- Uniqueness of `⇒⋆`: I1 fixes it within languages and `(⋆)` across them. -/
lemma Rep.eq_toRel (hR : CrossImp R) (h : Rep R T) : R = T.toRel := by
  funext x y
  cases x <;> cases y
  exacts [propext (hR.1.ext _ _), propext (h.1.outer _ _), propext (h.1.inner _ _),
    propext (hR.ext₂ _ _)]

/-- **Theorem 2.** `T` is a translation iff there is a unique `⇒⋆` satisfying I1–I4 and `(⋆±)`. -/
theorem theorem2 : T.IsTranslation ↔ ∃! R, CrossImp R ∧ Rep R T := by
  constructor
  · exact fun h => ⟨T.toRel, ⟨crossImp_toRel h, rep_toRel h⟩, fun R hR => hR.2.eq_toRel hR.1⟩
  · rintro ⟨R, ⟨hR, h⟩, -⟩
    exact ⟨galApprox_of_rep hR h, galApprox_of_rep hR.swap h.swap⟩

lemma Rep.isTranslation (hR : CrossImp R) (h : Rep R T) : T.IsTranslation :=
  theorem2.2 ⟨R, ⟨hR, h⟩, fun _ h' => (h'.2.eq_toRel h'.1).trans (h.eq_toRel hR).symm⟩

/-- **Theorem 2**, formula `(T-from-imp)`: given I1–I2, `(⋆±)` say exactly that `T⁻ᵢⱼ λ` is the
most general `η` with `η ⇒⋆ λ` and `T⁺ᵢⱼ λ` the most specific `η` with `λ ⇒⋆ η`. Read in `LSⱼ`,
so the latter is `∗` when no `η ∈ LLⱼ` works (`⋀∅ = ∗`). The maximum/minimum exists outright:
completeness of `Lⱼ` and the `η†`-argument in the paper are not needed. -/
theorem theorem2_formula (hR : CrossImp R) : Represents R T ↔
    ∀ x, IsGreatest {y | R (inr y) (inl x)} (T.inn x) ∧ IsLeast {y | R (inl x) (inr y)} (T.out x) :=
  ⟨fun h x => ⟨⟨(h.inner x _).2 le_rfl, fun y hy => (h.inner x y).1 hy⟩,
      ⟨(h.outer x _).2 le_rfl, fun y hy => (h.outer x y).1 hy⟩⟩,
    fun H => ⟨fun x _ => ⟨fun hy => (H x).1.2 hy, fun hy => hR.1.trans ((hR.ext₂ _ _).2 hy) (H x).1.1⟩,
      fun x _ => ⟨fun hy => (H x).2.2 hy, fun hy => hR.1.trans (H x).2.1 ((hR.ext₂ _ _).2 hy)⟩⟩⟩

end TransOps

end Theorem2


/-! # Section 5: joint state spaces (Definitions 1–2, Proposition 3, Theorem 4, Lemmas 2–3) -/

section StateSpace

open Set
/-! ### Boolean embeddings into a relativization (Definitions 1, 3 and 4) -/

/-- A Boolean embedding of `γ` into the relativization `α|_κ = {x ∈ α | x ≤ κ}` of `α` to some
`κ ∈ α`: an injective bounded lattice homomorphism `γ → Set.Iic κ`. As `γ` and `α|_κ` are Boolean
algebras (the latter with top `κ` and complement `x ↦ xᶜ ⊓ κ`), this is an injective homomorphism
of Boolean algebras. These are the maps of Definitions 1 (`vᵢ : LLᵢ → 2^{Ωᵢ}`, with `α = 2^Ω` and
`κ = Ωᵢ`), 3 (`εᵢ : LL → LLᵢ|_{κᵢ}`) and 4 (`πᵢ : LLᵢ → LL|_{κᵢ}`). -/
structure RelEmb (γ α : Type*) [BooleanAlgebra γ] [BooleanAlgebra α] where
  /-- the top `κ` of the relativization `α|_κ` -/
  κ : α
  /-- the homomorphism `γ → α|_κ` -/
  hom : BoundedLatticeHom γ (Iic κ)
  inj : Function.Injective hom

namespace RelEmb

variable {γ α : Type*} [BooleanAlgebra γ] [BooleanAlgebra α] (ε : RelEmb γ α)

/-- The underlying map `γ → α`. -/
def toFun : γ → α := fun x => (ε.hom x : α)

instance : CoeFun (RelEmb γ α) fun _ => γ → α := ⟨toFun⟩

lemma injective : Function.Injective ε := fun _ _ h => ε.inj (Subtype.ext h)
lemma le_κ (x : γ) : ε x ≤ ε.κ := (ε.hom x).2
lemma map_top : ε ⊤ = ε.κ := congrArg Subtype.val (TopHomClass.map_top ε.hom)
lemma map_bot : ε ⊥ = ⊥ := congrArg Subtype.val (BotHomClass.map_bot ε.hom)
lemma map_inf (x y : γ) : ε (x ⊓ y) = ε x ⊓ ε y := congrArg Subtype.val (InfHomClass.map_inf ε.hom x y)
lemma map_sup (x y : γ) : ε (x ⊔ y) = ε x ⊔ ε y := congrArg Subtype.val (SupHomClass.map_sup ε.hom x y)

/-- `ε (¬x) = ¬ε x ∧ κ`: `ε` sends complements to complements in `α|_κ`. -/
lemma map_compl (x : γ) : ε xᶜ = (ε x)ᶜ ⊓ ε ⊤ := by
  have h1 : ε xᶜ ⊓ ε x = ⊥ := by rw [← map_inf, compl_inf_self, map_bot]
  have h2 : ε x ⊔ ε xᶜ = ε ⊤ := by rw [← map_sup, sup_compl_eq_top]
  rw [← h2, inf_sup_left, compl_inf_self, bot_sup_eq, eq_comm, inf_eq_right]
  exact le_compl_iff_disjoint_right.2 (disjoint_iff.2 h1)

/-- `ε` preserves relative negation: `ε (¬x ∧ y) = ¬ε x ∧ ε y`. -/
lemma map_sdiff (x y : γ) : ε (xᶜ ⊓ y) = (ε x)ᶜ ⊓ ε y := by
  rw [map_inf, map_compl, inf_assoc, map_top, inf_eq_right.2 (ε.le_κ y)]

/-- The remarks after Definitions 1, 3 and 4: `ε` preserves and reflects `⇒`. -/
lemma le_iff {x y : γ} : ε x ≤ ε y ↔ x ≤ y :=
  ⟨fun h => inf_eq_left.1 (ε.injective (by rw [ε.map_inf]; exact inf_eq_left.2 h)),
    fun h => by rw [← inf_eq_left.2 h, ε.map_inf]; exact inf_le_right⟩

/-- The Boolean embedding into `α|_{f ⊤}` given by an injective `f : γ → α` that preserves `∧` and
relative negation (the converse direction of `exists_iff`). -/
def ofInfSdiff (f : γ → α) (hinf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (hsdiff : ∀ x y, f (xᶜ ⊓ y) = (f x)ᶜ ⊓ f y) (hinj : Function.Injective f) : RelEmb γ α :=
  have hmono : ∀ {x y : γ}, x ≤ y → f x ≤ f y := fun h => by
    rw [← inf_eq_left.2 h, hinf]; exact inf_le_right
  have hsup : ∀ x y, f (x ⊔ y) = f x ⊔ f y := fun x y =>
    le_antisymm
      (calc f (x ⊔ y) = (f x ⊓ f (x ⊔ y)) ⊔ ((f x)ᶜ ⊓ f (x ⊔ y)) := by
              rw [← inf_sup_right, sup_compl_eq_top, top_inf_eq]
        _ ≤ f x ⊔ f y := by
              rw [← hsdiff, inf_sup_left, compl_inf_self, bot_sup_eq]
              exact sup_le_sup inf_le_left (hmono inf_le_right))
      (sup_le (hmono le_sup_left) (hmono le_sup_right))
  { κ := f ⊤
    hom :=
      { toFun := fun x => ⟨f x, hmono le_top⟩
        map_sup' := fun x y => Subtype.ext (hsup x y)
        map_inf' := fun x y => Subtype.ext (hinf x y)
        map_top' := rfl
        map_bot' := Subtype.ext (by simpa using hsdiff ⊤ ⊤) }
    inj := fun _ _ h => hinj (congrArg Subtype.val h) }

lemma coe_ofInfSdiff (f : γ → α) (hinf hsdiff hinj) :
    ⇑(ofInfSdiff f hinf hsdiff hinj) = f := rfl

/-- The remark after Definitions 1, 3 and 4: an injective `f : γ → α` is a Boolean embedding into
`α|_{f ⊤}` iff it preserves `∧` and relative negation, `f (¬x ∧ y) = ¬f x ∧ f y`. -/
theorem exists_iff {f : γ → α} (hf : Function.Injective f) :
    (∃ ε : RelEmb γ α, ⇑ε = f) ↔
      (∀ x y, f (x ⊓ y) = f x ⊓ f y) ∧ ∀ x y, f (xᶜ ⊓ y) = (f x)ᶜ ⊓ f y :=
  ⟨by rintro ⟨ε, rfl⟩; exact ⟨ε.map_inf, ε.map_sdiff⟩,
    fun ⟨h1, h2⟩ => ⟨ofInfSdiff f h1 h2 hf, rfl⟩⟩

/-- Extension to `LS`, with `∗ ↦ ∗`. -/
def ext : WithTop γ → WithTop α := WithTop.map ε

@[simp] lemma ext_coe (x : γ) : ε.ext x = ↑(ε x) := rfl
@[simp] lemma ext_top : ε.ext ⊤ = ⊤ := rfl
lemma ext_le_ext {x y : WithTop γ} : ε.ext x ≤ ε.ext y ↔ x ≤ y := WithTop.map_le_iff _ ε.le_iff

end RelEmb

/-- Injectivity cannot be weakened to non-constancy in `RelEmb.exists_iff` (or the remarks after Definitions 1, 3 and 4):
`Prod.fst : 2² → 2` preserves `∧` and relative negation and is non-constant, yet `(0,1) ⇏ ⊥` while
`fst (0,1) ⇒ fst ⊥`. -/
lemma nonconst_not_enough :
    (∀ x y : Bool × Bool, (x ⊓ y).1 = x.1 ⊓ y.1 ∧ (xᶜ ⊓ y).1 = x.1ᶜ ⊓ y.1) ∧
      (⊥ : Bool × Bool).1 ≠ (⊤ : Bool × Bool).1 ∧
      (false, true).1 ≤ (⊥ : Bool × Bool).1 ∧ ¬ (false, true) ≤ (⊥ : Bool × Bool) :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, by decide, le_rfl, fun h => absurd h.2 (by decide)⟩

/-- The maps `vᵢ : LLᵢ → 2^{Ωᵢ}` of a joint state-space (Definition 1): Boolean embeddings into
`2^Ω` relativized to `Ωᵢ = vᵢ tᵢ ⊆ Ω` (the field `κ`). -/
abbrev StateEmb (α Ω : Type*) [BooleanAlgebra α] := RelEmb α (Set Ω)

/-! ### Semantic translation and Proposition 3 -/

variable {α β Ω : Type*} [BooleanAlgebra α] [BooleanAlgebra β]

/-- **Definition 2**: `vⱼ ∘ T ∘ vᵢ⁻¹` is the semantic translation of the joint state-space
(direction `1 → 2`): for `E = v₁ λ`,
`v₂ (T⁻₁₂ λ)` is the largest member of `Σ₂* = Σ₂ ∪ {∗}` below `E` (so it equals
`⋃{F ∈ Σ₂ | F ⊆ E}`, and this union lies in `Σ₂`), and `v₂ (T⁺₁₂ λ)` is the smallest member of
`Σ₂*` above `E` (so it equals `⋂{F ∈ Σ₂ | E ⊆ F}`, with `⋂∅ = ∗`). -/
def IsSemTrans (v₁ : StateEmb α Ω) (v₂ : StateEmb β Ω) (T : TransOps α β) : Prop :=
  ∀ x, IsGreatest {F ∈ range v₂.ext | F ≤ v₁.ext x} (v₂.ext (T.inn x)) ∧
    IsLeast {F ∈ range v₂.ext | v₁.ext x ≤ F} (v₂.ext (T.out x))

section OrderEmb
variable {B C : Type*} [Preorder B] [Preorder C] {e : B → C}

lemma isGreatest_range_iff (he : ∀ {y y'}, e y ≤ e y' ↔ y ≤ y') {c : C} {b : B} :
    IsGreatest {F ∈ range e | F ≤ c} (e b) ↔ ∀ y, e y ≤ c ↔ y ≤ b :=
  ⟨fun ⟨⟨_, hb⟩, hub⟩ y => ⟨fun hy => he.1 (hub ⟨⟨y, rfl⟩, hy⟩), fun hy => (he.2 hy).trans hb⟩,
    fun H => ⟨⟨⟨b, rfl⟩, (H b).2 le_rfl⟩, by rintro _ ⟨⟨y, rfl⟩, hy⟩; exact he.2 ((H y).1 hy)⟩⟩

lemma isLeast_range_iff (he : ∀ {y y'}, e y ≤ e y' ↔ y ≤ y') {c : C} {b : B} :
    IsLeast {F ∈ range e | c ≤ F} (e b) ↔ ∀ y, c ≤ e y ↔ b ≤ y :=
  ⟨fun ⟨⟨_, hb⟩, hlb⟩ y => ⟨fun hy => he.1 (hlb ⟨⟨y, rfl⟩, hy⟩), fun hy => hb.trans (he.2 hy)⟩,
    fun H => ⟨⟨⟨b, rfl⟩, (H b).2 le_rfl⟩, by rintro _ ⟨⟨y, rfl⟩, hy⟩; exact he.2 ((H y).1 hy)⟩⟩

end OrderEmb

variable {v₁ : StateEmb α Ω} {v₂ : StateEmb β Ω} {T : TransOps α β} {R : XRel α β}

/-- Unfolding `IsSemTrans`: `v₂(η) ⊆ v₁(λ) ↔ η ⇒ T⁻λ` and `v₁(λ) ⊆ v₂(η) ↔ T⁺λ ⇒ η`, on `LS`. -/
lemma isSemTrans_iff : IsSemTrans v₁ v₂ T ↔ (∀ x y, v₂.ext y ≤ v₁.ext x ↔ y ≤ T.inn x) ∧
    ∀ x y, v₁.ext x ≤ v₂.ext y ↔ T.out x ≤ y := by
  simp only [IsSemTrans, isGreatest_range_iff v₂.ext_le_ext, isLeast_range_iff v₂.ext_le_ext,
    forall_and]

open TransOps in
/-- **Proposition 3**, `(1) ⇔ (2)`: `⇒⋆` is set inclusion iff `V = vⱼ ∘ T ∘ vᵢ⁻¹`.
Item (3), `T = vⱼ⁻¹ ∘ V ∘ vᵢ`, is the same statement since each `vᵢ` is a bijection onto `Σᵢ`.
Completeness of the languages is not needed. -/
theorem prop3 (hR : CrossImp R) (h : Rep R T) :
    (∀ (a : α) (b : β), (R (inr b) (inl a) ↔ v₂ b ⊆ v₁ a) ∧ (R (inl a) (inr b) ↔ v₁ a ⊆ v₂ b)) ↔
      IsSemTrans v₁ v₂ T ∧ IsSemTrans v₂ v₁ T.swap := by
  have hT := h.isTranslation hR
  rw [isSemTrans_iff, isSemTrans_iff]
  constructor
  · intro H
    have I : ∀ x y, v₂.ext y ≤ v₁.ext x ↔ y ≤ T.inn x := by
      intro x y
      induction x using WithTop.recTopCoe with
      | top => simp [inn_top hT.1]
      | coe a =>
        induction y using WithTop.recTopCoe with
        | top => simpa using h.inn_coe_ne_top hR a
        | coe b => rw [← h.1.inner, (H a b).1]; simp
    have O : ∀ x y, v₁.ext x ≤ v₂.ext y ↔ T.out x ≤ y := by
      intro x y
      induction y using WithTop.recTopCoe with
      | top => simp
      | coe b =>
        induction x using WithTop.recTopCoe with
        | top => simp [out_top hT.1]
        | coe a => rw [← h.1.outer, (H a b).2]; simp
    exact ⟨⟨I, O⟩, fun y x => (O x y).trans (hT.2.galois _ _), fun y x => (I x y).trans
      (hT.1.galois _ _).symm⟩
  · rintro ⟨⟨I, O⟩, -⟩ a b
    rw [h.1.inner, h.1.outer, ← I, ← O]; simp

/-! ### Negation consistency (I5) and restricted duality (C3) -/

/-- Postulate I5 for `(i, j) = (1, 2)`. -/
structure NegCons₁₂ (R : XRel α β) : Prop where
  /-- I5 (Negation consistency): if `λ ⇒⋆ tⱼ` and `η ⇒⋆ ¬λ` then `λ ⇒⋆ ¬η`. -/
  neg : ∀ (a : α) (b : β), R (inl a) (inr (⊤ : β)) → R (inr b) (inl (aᶜ : α)) →
    R (inl a) (inr (bᶜ : β))

/-- `⇒⋆` satisfies I5 (both instances `(1,2)` and `(2,1)`). -/
def NegCons (R : XRel α β) : Prop := NegCons₁₂ R ∧ NegCons₁₂ (swapRel R)

lemma NegCons.swap (h : NegCons R) : NegCons (swapRel R) := ⟨h.2, by simpa using h.1⟩

namespace TransOps

/-- C3 for `(i, j) = (1, 2)`. -/
structure RDual₁₂ (T : TransOps α β) : Prop where
  /-- C3 (Restricted duality), for `λ` with `T⁺ᵢⱼ λ = η ≠ ∗`. -/
  rdual : ∀ (a : α) (b : β), T.out a = b → T.inn (aᶜ : α) = ((bᶜ : β) : WithTop β) ⊓ T.inn (⊤ : α)

/-- C3 for `(1,2)` and `(2,1)`. -/
def RDual (T : TransOps α β) : Prop := T.RDual₁₂ ∧ T.swap.RDual₁₂

/-- Theorem 4, `(1) ⇔ (2)`: given I1–I4 and `(⋆±)`, I5 gives C3 (direction `1 → 2`). -/
lemma rdual₁₂_of_rep (hR : CrossImp R) (hN : NegCons R) (h : Rep R T) : T.RDual₁₂ := by
  refine ⟨fun a b hb => ?_⟩
  -- C3. Write `T⁻(¬λ) = c` and `T⁻(tᵢ) = e`, both in `LLⱼ`.
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 (h.inn_coe_ne_top hR (aᶜ))
  obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.1 (h.inn_coe_ne_top hR ⊤)
  rw [← hc, ← he, ← WithTop.coe_inf, WithTop.coe_inj]
  -- `λ ⇒⋆ tⱼ`, since `T⁺λ = b ⇒ⱼ tⱼ`.
  have hlt : R (inl a) (inr (⊤ : β)) := (h.1.outer _ _).2 (hb ▸ WithTop.coe_le_coe.2 le_top)
  apply le_antisymm
  · -- `T⁻(¬λ) ⇒⋆ ¬λ`, so by I5 `λ ⇒⋆ ¬T⁻(¬λ)`, i.e. `T⁺λ ⇒ⱼ ¬T⁻(¬λ)`; and T3.
    have h5 := hN.1.neg a c hlt ((h.1.inner _ _).2 hc.le)
    rw [h.1.outer, hb, WithTop.coe_le_coe] at h5
    refine le_inf (le_compl_comm.1 h5) (WithTop.coe_le_coe.1 ?_)
    rw [hc, he]; exact (galApprox_of_rep hR h).galois.monotone_u (WithTop.coe_le_coe.2 le_top)
  · -- `d := ¬T⁺λ ∧ T⁻tᵢ ⇒⋆ tᵢ` and `λ ⇒⋆ T⁺λ ⇒ⱼ ¬d`; so by I5 (`(j,i)`), `d ⇒⋆ ¬λ`.
    have hd : R (inr ↑(bᶜ ⊓ e)) (inl (⊤ : α)) := (h.1.inner _ _).2 (by rw [← he]; simp)
    have hld : R (inl a) (inr ↑(bᶜ ⊓ e)ᶜ) :=
      (h.1.outer _ _).2 (by rw [hb, WithTop.coe_le_coe, compl_inf, compl_compl]; exact le_sup_left)
    have h5 := hN.2.neg (bᶜ ⊓ e) a hd hld
    rw [← WithTop.coe_le_coe, hc]; exact (h.1.inner _ _).1 h5

/-- Theorem 4, `(1) ⇔ (2)`: C3 gives I5 (direction `1 → 2`), C3 applied to `T⁺λ = c ≠ ∗`. -/
lemma negCons₁₂_toRel (h : T.RDual₁₂) : NegCons₁₂ T.toRel where
  neg a b h₁ h₂ := by
    simp only [toRel] at *
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h₁)
    rw [h.rdual a c hc.symm, le_inf_iff, WithTop.coe_le_coe] at h₂
    rw [← hc, WithTop.coe_le_coe]
    exact le_compl_comm.1 h₂.1

lemma negCons_toRel (h : T.IsTranslation) (h' : T.RDual) : NegCons T.toRel :=
  ⟨negCons₁₂_toRel h'.1, by rw [swapRel_toRel h]; exact negCons₁₂_toRel h'.2⟩

end TransOps

/-! ### Theorem 4, `(3) ⇒ (1)` -/

/-- C1–C3 for `1 → 2` from the existence of a joint state-space. -/
lemma galApprox_rdual₁₂_of_semTrans (h : IsSemTrans v₁ v₂ T) (h' : IsSemTrans v₂ v₁ T.swap) :
    T.GalApprox ∧ T.RDual₁₂ := by
  obtain ⟨I, O⟩ := isSemTrans_iff.1 h
  obtain ⟨-, O'⟩ := isSemTrans_iff.1 h'
  -- C1 is the chain of equivalences in the paper.
  refine ⟨⟨fun y x => (O' y x).symm.trans (I x y), fun x => ?_⟩, ⟨fun a c hc => ?_⟩⟩
  · -- C2: `v₂(T⁻λ) ⊆ v₁ λ ⊆ v₂(T⁺λ)`.
    exact v₂.ext_le_ext.1 (((I x _).2 le_rfl).trans ((O x _).2 le_rfl))
  · -- C3: for `η ∈ LL₂`, `η ⇒ ¬T⁺λ ↔ v₁ λ ∩ v₂ η = ∅`, and `v₂ η ⊆ v₁(¬λ) ↔ v₂ η ⊆ v₁ tᵢ \ v₁ λ`.
    have hsub : v₁ a ≤ v₂ ⊤ := by
      simpa using (O a (⊤ : β)).2 (by rw [hc]; exact WithTop.coe_le_coe.2 le_top)
    refine eq_of_forall_le_iff fun y => ?_
    rw [← I, le_inf_iff, ← I]
    induction y using WithTop.recTopCoe with
    | top => simp
    | coe b =>
      have key : b ≤ cᶜ ↔ Disjoint (v₁ a) (v₂ b) := by
        rw [le_compl_comm, ← WithTop.coe_le_coe, ← hc, ← O]
        simp [v₂.map_compl, hsub, le_compl_iff_disjoint_right]
      simp [key, v₁.map_compl, le_compl_iff_disjoint_right, disjoint_comm]

/-! ### Ultrafilters (as predicates) and bi-states -/

/-- `S ⊆ LLᵢ` is empty or an ultrafilter. Equivalently — the form used here — membership in `S`
commutes with `∧` and with relative negation `¬a ∧ a'`. -/
structure EmptyOrUltra (S : α → Prop) : Prop where
  inf : ∀ a a', S (a ⊓ a') ↔ S a ∧ S a'
  sdiff : ∀ a a', S (aᶜ ⊓ a') ↔ S a' ∧ ¬ S a

/-- An ultrafilter: a nonempty `EmptyOrUltra` set, i.e. one containing `tᵢ`. -/
structure IsUltra (S : α → Prop) : Prop extends EmptyOrUltra S where
  top : S ⊤

lemma emptyOrUltra_false : EmptyOrUltra fun _ : α => False := ⟨by simp, by simp⟩

namespace IsUltra
variable {U : α → Prop} (hU : IsUltra U) {a a' : α}
include hU

lemma mono (h : a ≤ a') (ha : U a) : U a' := ((hU.inf a a').1 (by rwa [inf_eq_left.2 h])).2
lemma compl : U aᶜ ↔ ¬ U a := by simpa [hU.top] using hU.sdiff a ⊤
lemma not_bot : ¬ U ⊥ := by simpa [hU.top] using hU.compl (a := ⊤)

end IsUltra

/-- Ultrafilter lemma (from Mathlib's prime ideal theorem): a filter `F` with `b ∉ F` extends
to an ultrafilter `U` with `b ∉ U`. -/
lemma exists_ultra {F : Order.PFilter α} {b : α} (hb : b ∉ F) :
    ∃ U : α → Prop, IsUltra U ∧ (∀ a ∈ F, U a) ∧ ¬ U b := by
  obtain ⟨J, hJ, hbJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal
    (F := F) (I := Order.Ideal.principal b)
    (Set.disjoint_left.2 fun a ha hab => hb (Order.PFilter.mem_of_le hab ha))
  have hi : ∀ a a', a ⊓ a' ∈ J ↔ a ∈ J ∨ a' ∈ J := fun a a' =>
    ⟨hJ.mem_or_mem, fun h => h.elim (J.lower inf_le_left) (J.lower inf_le_right)⟩
  have hc : ∀ a, aᶜ ∈ J ↔ a ∉ J := fun a =>
    ⟨fun h h' => hJ.toIsProper.top_notMem (by simpa using J.sup_mem h' h),
      hJ.compl_mem_of_notMem⟩
  refine ⟨(· ∉ J), ⟨⟨fun a a' => ?_, fun a a' => ?_⟩, hJ.toIsProper.top_notMem⟩,
    fun a ha haJ => Set.disjoint_left.1 hFJ ha haJ, fun h => h (hbJ Order.Ideal.mem_principal_self)⟩
  · simp [hi]
  · simp [hi, hc, and_comm]

variable (R)

/-- A *bi-state* (proof of Theorem 4): a nonempty, `⇒⋆`-upward closed `ω ⊆ LS₁ ∪ LS₂` whose traces
`ω ∩ LLᵢ` are empty or ultrafilters. (The paper's *pre-bi-states* are not needed.) -/
structure IsBiState (ω : Set (WithTop α ⊕ WithTop β)) : Prop where
  nonempty : ω.Nonempty
  upward : ∀ {x y}, R x y → x ∈ ω → y ∈ ω
  ultra₁ : EmptyOrUltra fun a : α => inl ↑a ∈ ω
  ultra₂ : EmptyOrUltra fun b : β => inr ↑b ∈ ω

variable {R}

lemma IsBiState.swap {ω : Set (WithTop β ⊕ WithTop α)} (h : IsBiState (swapRel R) ω) :
    IsBiState R (Sum.swap ⁻¹' ω) :=
  ⟨let ⟨x, hx⟩ := h.nonempty; ⟨x.swap, by simpa⟩,
    fun hxy hx => h.upward (by simpa [swapRel] using hxy) hx, h.ultra₂, h.ultra₁⟩

/-- **Lemma 2** (the case used: `F = U` an ultrafilter): if `tⱼ ∈ ⇑⋆U`, then `⇑⋆U ∩ LLⱼ` is a
proper filter. -/
lemma lemma2 (hR : CrossImp R) {U : α → Prop} (hU : IsUltra U)
    (ht : ∃ a, U a ∧ R (inl a) (inr (⊤ : β))) :
    ∃ G : Order.PFilter β, (∀ b, b ∈ G ↔ ∃ a, U a ∧ R (inl a) (inr b)) ∧ (⊥ : β) ∉ G := by
  have hG : Order.IsPFilter {b : β | ∃ a, U a ∧ R (inl a) (inr b)} := by
    refine .of_def (let ⟨a, ha⟩ := ht; ⟨⊤, a, ha⟩) ?_ ?_
    · -- closed under `∧`, by I4 applied to `{η, η'}`
      rintro b ⟨a, ha, hab⟩ b' ⟨a', ha', hab'⟩
      refine ⟨b ⊓ b', ⟨a ⊓ a', (hU.inf a a').2 ⟨ha, ha'⟩, ?_⟩, inf_le_left, inf_le_right⟩
      refine hR.1.inf _ {↑b, ↑b'} _ (by rw [WithTop.coe_inf]; exact isGLB_pair) ?_
      rintro y (rfl | rfl)
      · exact hR.1.trans ((hR.1.ext _ _).2 (WithTop.coe_le_coe.2 inf_le_left)) hab
      · exact hR.1.trans ((hR.1.ext _ _).2 (WithTop.coe_le_coe.2 inf_le_right)) hab'
    · rintro b b' hbb' ⟨a, ha, hab⟩
      exact ⟨a, ha, hR.1.trans hab ((hR.ext₂ _ _).2 (WithTop.coe_le_coe.2 hbb'))⟩
  refine ⟨hG.toPFilter, fun _ => Iff.rfl, ?_⟩
  -- proper: `λ ⇒⋆ fⱼ ⇒⋆ fᵢ` would give `λ = fᵢ`
  intro hb
  obtain ⟨a, ha, hab⟩ : ∃ a, U a ∧ R (inl a) (inr (⊥ : β)) := hb
  rw [WithTop.coe_bot] at hab
  have := (hR.1.ext _ _).1 (hR.1.trans hab (show R (inr ⊥) (inl ⊥) from hR.2.bot))
  rw [← WithTop.coe_bot, WithTop.coe_le_coe, le_bot_iff] at this
  exact hU.not_bot (this ▸ ha)

/-- The set `U ∪ V ∪ {∗₁, ∗₂}` of Lemma 3. -/
def glue (U : α → Prop) (V : β → Prop) : Set (WithTop α ⊕ WithTop β) :=
  {z | (∀ a : α, z = inl ↑a → U a) ∧ ∀ b : β, z = inr ↑b → V b}

section glue
variable {U : α → Prop} {V : β → Prop}
@[simp] lemma mem_glue_inl (a : α) : inl ↑a ∈ glue U V ↔ U a := by simp [glue]
@[simp] lemma mem_glue_inr (b : β) : inr ↑b ∈ glue U V ↔ V b := by simp [glue]
@[simp] lemma mem_glue_inl_top : inl ⊤ ∈ glue U V := by simp [glue]
@[simp] lemma mem_glue_inr_top : inr ⊤ ∈ glue U V := by simp [glue]
end glue

/-- **Lemma 3** (with `G = V` an ultrafilter, the case used): if `tⱼ ∈ ⇑⋆U` and
`⇑⋆U ∩ LLⱼ ⊆ V`, then `U ∪ V ∪ {∗₁, ∗₂}` is a bi-state. -/
lemma lemma3 (hR : CrossImp R) (hN : NegCons₁₂ R) {U : α → Prop} {V : β → Prop} (hU : IsUltra U) (hV : IsUltra V)
    (ht : ∃ a, U a ∧ R (inl a) (inr (⊤ : β)))
    (hUV : ∀ (a : α) (b : β), U a → R (inl a) (inr b) → V b) :
    IsBiState R (glue U V) := by
  refine ⟨⟨inl ⊤, by simp⟩, ?_, by simpa using hU.1, by simpa using hV.1⟩
  rintro x (y | y) hxy hx
  · induction y using WithTop.recTopCoe with
    | top => simp
    | coe a' =>
      rcases x with x | x <;> induction x using WithTop.recTopCoe
      · exact (hR.not_top_coe a' hxy).elim
      · -- `λ, λ' ∈ LLᵢ`: I1, and `U` is upward closed
        exact (mem_glue_inl _).2 (hU.mono (WithTop.coe_le_coe.1 ((hR.1.ext _ _).1 hxy))
          ((mem_glue_inl _).1 hx))
      · exact (hR.not_top_coe a' (hR.1.trans hR.1.top hxy)).elim
      · -- `η ∈ LLⱼ`, `λ' ∈ LLᵢ`: if `λ' ∉ U`, then `φ = λ'' ∧ ¬λ' ∈ U` (with `λ'' ⇒⋆ tⱼ`)
        -- has `φ ⇒⋆ tⱼ` and `η ⇒⋆ λ' ⇒ ¬φ`, so I5 gives `¬η ∈ ⇑⋆U ⊆ V`; but `η ∈ V`.
        rename_i b
        refine (mem_glue_inl _).2 (by_contra fun ha' => ?_)
        obtain ⟨a₀, ha₀, ha₀t⟩ := ht
        have hφ : U (a₀ ⊓ a'ᶜ) := (hU.inf _ _).2 ⟨ha₀, hU.compl.2 ha'⟩
        have h1 : R (inl ↑(a₀ ⊓ a'ᶜ)) (inr (⊤ : β)) :=
          hR.1.trans ((hR.1.ext _ _).2 (WithTop.coe_le_coe.2 inf_le_left)) ha₀t
        have h2 : R (inr b) (inl ↑(a₀ ⊓ a'ᶜ)ᶜ) :=
          hR.1.trans hxy ((hR.1.ext _ _).2 (WithTop.coe_le_coe.2 (by simp)))
        exact (hV.compl.1 (hUV _ _ hφ (hN.neg _ _ h1 h2))) ((mem_glue_inr _).1 hx)
  · induction y using WithTop.recTopCoe with
    | top => simp
    | coe b' =>
      rcases x with x | x <;> induction x using WithTop.recTopCoe
      · exact (hR.not_top_coe' b' hxy).elim
      · exact (mem_glue_inr _).2 (hUV _ _ ((mem_glue_inl _).1 hx) hxy)
      · exact (WithTop.not_top_le_coe b' ((hR.ext₂ _ _).1 hxy)).elim
      · exact (mem_glue_inr _).2 (hV.mono (WithTop.coe_le_coe.1 ((hR.ext₂ _ _).1 hxy))
          ((mem_glue_inr _).1 hx))

/-- `LL₁ ∪ LL₂ ⊆ LS₁ ∪ LS₂`. -/
def emb : α ⊕ β → WithTop α ⊕ WithTop β := Sum.map (↑) (↑)

@[simp] lemma emb_inl (a : α) : emb (inl a : α ⊕ β) = inl ↑a := rfl
@[simp] lemma emb_inr (b : β) : emb (inr b : α ⊕ β) = inr ↑b := rfl
@[simp] lemma swap_emb (z : α ⊕ β) : (emb z).swap = emb z.swap := by cases z <;> rfl

/-- The core of Theorem 4, `(2) ⇒ (3)`: if `λ ∈ LL₁`, `z ∈ LL₁ ∪ LL₂` and `λ ⇏⋆ z`, some bi-state
contains `λ` but not `z`. `hmax` provides the greatest `κ` with `κ ⇒⋆ η`
(it is `T⁻₂₁ η`; the paper obtains it as a supremum, using completeness). -/
lemma exists_biState (hR : CrossImp R) (hN : NegCons₁₂ R)
    (hmax : ∀ b : β, ∃ c : WithTop α, ∀ κ, R (inl κ) (inr ↑b) ↔ κ ≤ c)
    (a : α) (z : α ⊕ β) (h : ¬ R (inl ↑a) (emb z)) :
    ∃ ω, IsBiState R ω ∧ inl ↑a ∈ ω ∧ emb z ∉ ω := by
  -- `φ`: the most general `κ ∈ LL₁` with `κ ⇒⋆ z`
  obtain ⟨φ, hφ⟩ : ∃ φ : α, ∀ κ : α, R (inl ↑κ) (emb z) ↔ κ ≤ φ := by
    rcases z with a' | b
    · exact ⟨a', fun κ => (hR.1.ext _ _).trans WithTop.coe_le_coe⟩
    · obtain ⟨c, hc⟩ := hmax b
      obtain ⟨φ, rfl⟩ := WithTop.ne_top_iff_exists.1 fun hc' =>
        hR.not_top_coe' b ((hc ⊤).2 hc'.ge)
      exact ⟨φ, fun κ => (hc κ).trans WithTop.coe_le_coe⟩
  -- an ultrafilter `U ∋ λ` with `φ ∉ U`; then nothing in `U` implies `z`
  obtain ⟨U, hU, haU, hφU⟩ := exists_ultra (F := Order.PFilter.principal a) (b := φ)
    fun h' => h ((hφ a).2 h')
  replace haU : U a := haU a (Order.PFilter.mem_principal.2 le_rfl)
  have hzU : ∀ κ, U κ → ¬ R (inl ↑κ) (emb z) := fun κ hκ hr => hφU (hU.mono ((hφ κ).1 hr) hκ)
  by_cases ht : ∃ κ, U κ ∧ R (inl κ) (inr (⊤ : β))
  · -- `G = ⇑⋆U ∩ LL₂` is a proper filter (Lemma 2); extend it to `V`, avoiding `z` if `z ∈ LL₂`.
    obtain ⟨G, hG, hGbot⟩ := lemma2 hR hU ht
    obtain ⟨V, hV, hGV, hzV⟩ := exists_ultra (F := G) (b := z.elim (fun _ => ⊥) id) (by
      rcases z with a' | b
      · exact hGbot
      · exact fun hb => let ⟨κ, hκ, hr⟩ := (hG b).1 hb; hzU κ hκ hr)
    refine ⟨glue U V, lemma3 hR hN hU hV ht fun κ b hκ hr => hGV b ((hG b).2 ⟨κ, hκ, hr⟩),
      by simpa using haU, ?_⟩
    rcases z with a' | b
    · simpa using fun h' => hzU a' h' ((hR.1.ext _ _).2 le_rfl)
    · simpa using hzV
  · -- otherwise `ω = ⇑⋆U` is already a bi-state, with empty trace on `LL₂`
    refine ⟨{x | ∃ κ, U κ ∧ R (inl ↑κ) x}, ⟨⟨_, a, haU, (hR.1.ext _ _).2 le_rfl⟩,
      fun hxy ⟨κ, hκ, hr⟩ => ⟨κ, hκ, hR.1.trans hr hxy⟩, ?_, ?_⟩,
      ⟨a, haU, (hR.1.ext _ _).2 le_rfl⟩, fun ⟨κ, hκ, hr⟩ => hzU κ hκ hr⟩
    · convert hU.1 using 1
      funext a'
      exact propext ⟨fun ⟨κ, hκ, hr⟩ => hU.mono (WithTop.coe_le_coe.1 ((hR.1.ext _ _).1 hr)) hκ,
        fun h => ⟨a', h, (hR.1.ext _ _).2 le_rfl⟩⟩
    · convert (emptyOrUltra_false : EmptyOrUltra fun _ : β => False) using 1
      funext b
      exact propext ⟨fun ⟨κ, hκ, hr⟩ => ht ⟨κ, hκ, hR.1.trans hr
        ((hR.ext₂ _ _).2 (WithTop.coe_le_coe.2 le_top))⟩, False.elim⟩

/-! ### Theorem 4 -/

open TransOps

/-- Theorem 4, `(2) ⇒ (3)`: the canonical joint state-space of bi-states. -/
theorem theorem4_23 {α β : Type u} [BooleanAlgebra α] [BooleanAlgebra β] {T : TransOps α β}
    {R : XRel α β} (hR : CrossImp R) (hN : NegCons R) (h : Rep R T) :
    ∃ (Ω : Type u) (v₁ : StateEmb α Ω) (v₂ : StateEmb β Ω),
      IsSemTrans v₁ v₂ T ∧ IsSemTrans v₂ v₁ T.swap := by
  -- events `ev z = {ω | z ∈ ω}` for `z ∈ LL₁ ∪ LL₂`
  let ev : α ⊕ β → Set {ω // IsBiState R ω} := fun z => {ω | emb z ∈ ω.1}
  -- `λ ⇒⋆ η` iff every bi-state containing `λ` contains `η`
  have key : ∀ z z', R (emb z) (emb z') ↔ ev z ⊆ ev z' := by
    refine fun z z' => ⟨fun hr ω => ω.2.upward hr, fun H => by_contra fun hr => ?_⟩
    rcases z with a | b
    · obtain ⟨ω, hω, h1, h2⟩ := exists_biState hR hN.1 (fun b => ⟨T.inn' b, h.2.inner b⟩) a z' hr
      exact h2 (H (a := ⟨ω, hω⟩) h1)
    · obtain ⟨ω, hω, h1, h2⟩ := exists_biState hR.swap hN.2 (fun a => ⟨T.inn a, h.1.inner a⟩) b z'.swap
        (by simpa [swapRel] using hr)
      exact h2 (by simpa [ev] using H (a := ⟨_, hω.swap⟩) (by simpa [ev] using h1))
  have inj : ∀ z z', ev z = ev z' → R (emb z) (emb z') ∧ R (emb z') (emb z) := fun z z' he =>
    ⟨(key z z').2 he.le, (key z' z).2 he.ge⟩
  -- the canonical embeddings `vᵢ λ = {ω | λ ∈ ω}`, into `2^{Ωᵢ}` with `Ωᵢ = vᵢ tᵢ`
  -- (built from `∧` and relative negation, as in the remark after Definition 1)
  let v₁ : StateEmb α {ω // IsBiState R ω} :=
    RelEmb.ofInfSdiff (fun a => ev (inl a)) (fun a a' => Set.ext fun ω => ω.2.ultra₁.inf a a')
      (fun a a' => Set.ext fun ω => (ω.2.ultra₁.sdiff a a').trans and_comm) fun a a' he =>
      have h := inj _ _ he
      le_antisymm (WithTop.coe_le_coe.1 ((hR.1.ext _ _).1 h.1))
        (WithTop.coe_le_coe.1 ((hR.1.ext _ _).1 h.2))
  let v₂ : StateEmb β {ω // IsBiState R ω} :=
    RelEmb.ofInfSdiff (fun b => ev (inr b)) (fun b b' => Set.ext fun ω => ω.2.ultra₂.inf b b')
      (fun b b' => Set.ext fun ω => (ω.2.ultra₂.sdiff b b').trans and_comm) fun b b' he =>
      have h := inj _ _ he
      le_antisymm (WithTop.coe_le_coe.1 ((hR.ext₂ _ _).1 h.1))
        (WithTop.coe_le_coe.1 ((hR.ext₂ _ _).1 h.2))
  -- conclude with Proposition 3
  exact ⟨_, v₁, v₂, (prop3 hR h).1 fun a b => ⟨key (inr b) (inl a), key (inl a) (inr b)⟩⟩

/-- **Theorem 4.** For a tuple `T` of translation operators, the following are equivalent:
(1) `T` is a translation satisfying C3 (i.e. C1–C3); (2) the `⇒⋆` defined by `(⋆±)` satisfies
I1–I5; (3) there is a joint state-space whose semantic translation is `vⱼ ∘ T ∘ vᵢ⁻¹`.
Completeness of the languages is not needed. -/
theorem theorem4 {α β : Type u} [BooleanAlgebra α] [BooleanAlgebra β] (T : TransOps α β) :
    (T.IsTranslation ∧ T.RDual ↔ ∃ R, CrossImp R ∧ NegCons R ∧ Rep R T) ∧
    (T.IsTranslation ∧ T.RDual ↔ ∃ (Ω : Type u) (v₁ : StateEmb α Ω) (v₂ : StateEmb β Ω),
      IsSemTrans v₁ v₂ T ∧ IsSemTrans v₂ v₁ T.swap) := by
  refine ⟨⟨fun h => ⟨_, crossImp_toRel h.1, negCons_toRel h.1 h.2, rep_toRel h.1⟩,
      fun ⟨R, hR, hN, h⟩ => ⟨h.isTranslation hR, rdual₁₂_of_rep hR hN h,
        rdual₁₂_of_rep hR.swap hN.swap h.swap⟩⟩,
    ⟨fun h => theorem4_23 (crossImp_toRel h.1) (negCons_toRel h.1 h.2) (rep_toRel h.1), ?_⟩⟩
  rintro ⟨Ω, v₁, v₂, h, h'⟩
  obtain ⟨g, r⟩ := galApprox_rdual₁₂_of_semTrans h h'
  obtain ⟨g', r'⟩ := galApprox_rdual₁₂_of_semTrans h' h
  exact ⟨⟨g, g'⟩, r, r'⟩

end StateSpace


/-! # Section 6: common languages (Proposition 5) -/

section Common

open TransOps
section
variable {α β : Type*} [BooleanAlgebra α] [BooleanAlgebra β] {T : TransOps α β}
  {R : XRel α β}

/-! ### The four sets of Proposition 5 coincide -/

section
variable (hR : CrossImp R) (h : Rep R T) (a : α)
include hR h

/-- Prop. 5, `(1) ⇒ (2)`. -/
lemma prop5_12 (h1 : T.inn a = T.out a) : ∃ b : β, R (inl a) (inr b) ∧ R (inr b) (inl a) := by
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 (h.inn_coe_ne_top hR a)
  exact ⟨c, (h.1.outer _ _).2 (by rw [← h1, ← hc]), (h.1.inner _ _).2 hc.le⟩

/-- Prop. 5, `(2) ⇒ (3)`. (The paper cites T3 for `λ ⇒ T⁺ⱼᵢ T⁺ᵢⱼ λ`; it is Lemma 1 (i) and C2.) -/
lemma prop5_23 (h2 : ∃ b : β, R (inl a) (inr b) ∧ R (inr b) (inl a)) : T.out' (T.out a) = a := by
  have hT := h.isTranslation hR
  obtain ⟨b, hab, hba⟩ := h2
  exact le_antisymm ((h.2.outer _ _).1 (hR.1.trans ((hR.ext₂ _ _).2 ((h.1.outer _ _).1 hab)) hba))
    ((lemma1_i hT.2 _).trans (hT.2.approx _))

/-- Prop. 5, `(3) ⇒ (4)`: C1 twice; the reverse inequality is Lemma 1 (ii) with C2. -/
lemma prop5_34 (h3 : T.out' (T.out a) = a) : T.inn' (T.inn a) = a := by
  have hT := h.isTranslation hR
  exact le_antisymm ((hT.2.approx _).trans (lemma1_ii hT.1 _))
    ((hT.2.galois _ _).1 ((hT.1.galois _ _).1 h3.le))

/-- Prop. 5, `(4) ⇒ (1)`: C1 (the paper says `(⋆⁻)` twice; the second is `(⋆⁺)`) and C2. -/
lemma prop5_41 (h4 : T.inn' (T.inn a) = a) : T.inn a = T.out a := by
  have hT := h.isTranslation hR
  exact le_antisymm (hT.1.approx _) ((hT.2.galois _ _).2 h4.ge)

/-- **Proposition 5**, first part: the four sets coincide. -/
theorem prop5_sets :
    (T.inn a = T.out a ↔ ∃ b : β, R (inl a) (inr b) ∧ R (inr b) (inl a)) ∧
    (T.inn a = T.out a ↔ T.out' (T.out a) = a) ∧ (T.inn a = T.out a ↔ T.inn' (T.inn a) = a) :=
  have h41 := prop5_41 hR h a; have h34 := prop5_34 hR h a
  have h23 := prop5_23 hR h a; have h12 := prop5_12 hR h a
  ⟨⟨h12, fun h2 => h41 (h34 (h23 h2))⟩, ⟨fun h1 => h23 (h12 h1), fun h3 => h41 (h34 h3)⟩,
    ⟨fun h1 => h34 (h23 (h12 h1)), h41⟩⟩

end

/-! ### Closure properties of `λ ⇔⋆ η` -/

/-- `λ ⇔⋆ η` for `λ ∈ LL₁`, `η ∈ LL₂`. -/
def BiImp (R : XRel α β) (a : α) (b : β) : Prop := R (inl a) (inr b) ∧ R (inr b) (inl a)

/-- The perfectly translatable propositions: set (2) of Proposition 5. -/
def perfect (R : XRel α β) : Set α := {a | ∃ b, BiImp R a b}

variable (hR : CrossImp R)
include hR

/-- I4 for a pair. -/
lemma rel_inf {x : WithTop α} {b b' : β} (h1 : R (inl x) (inr b)) (h2 : R (inl x) (inr b')) :
    R (inl x) (inr ↑(b ⊓ b')) :=
  hR.1.inf x {↑b, ↑b'} _ (by rw [WithTop.coe_inf]; exact isGLB_pair) (by rintro y (rfl | rfl) <;> assumption)

lemma rel_sup {x : WithTop α} {b b' : β} (h1 : R (inr b) (inl x)) (h2 : R (inr b') (inl x)) :
    R (inr ↑(b ⊔ b')) (inl x) :=
  hR.1.sup x {↑b, ↑b'} _ (by rw [WithTop.coe_sup]; exact isLUB_pair) (by rintro y (rfl | rfl) <;> assumption)

lemma BiImp.unique {a : α} {b b' : β} (h : BiImp R a b) (h' : BiImp R a b') : b = b' :=
  WithTop.coe_le_coe.1 ((hR.ext₂ _ _).1 (hR.1.trans h.2 h'.1)) |>.antisymm
    (WithTop.coe_le_coe.1 ((hR.ext₂ _ _).1 (hR.1.trans h'.2 h.1)))

lemma BiImp.inj {a a' : α} {b : β} (h : BiImp R a b) (h' : BiImp R a' b) : a = a' :=
  WithTop.coe_le_coe.1 ((hR.1.ext _ _).1 (hR.1.trans h.1 h'.2)) |>.antisymm
    (WithTop.coe_le_coe.1 ((hR.1.ext _ _).1 (hR.1.trans h'.1 h.2)))

/-- `f₁ ⇔⋆ f₂` (I3). -/
lemma biImp_bot : BiImp R ⊥ ⊥ := by
  simpa [BiImp] using ⟨hR.1.bot, show R (inr ⊥) (inl ⊥) from hR.2.bot⟩

private lemma le_rel {a a' : α} (h : a ≤ a') : R (inl a) (inl a') :=
  (hR.1.ext _ _).2 (WithTop.coe_le_coe.2 h)

private lemma le_rel₂ {b b' : β} (h : b ≤ b') : R (inr b) (inr b') :=
  (hR.ext₂ _ _).2 (WithTop.coe_le_coe.2 h)

/-- Closure under `∧` (I4 in both directions). -/
lemma BiImp.inf {a a' : α} {b b' : β} (h : BiImp R a b) (h' : BiImp R a' b') :
    BiImp R (a ⊓ a') (b ⊓ b') :=
  ⟨rel_inf hR (hR.1.trans (le_rel hR inf_le_left) h.1) (hR.1.trans (le_rel hR inf_le_right) h'.1),
    rel_inf hR.swap (hR.1.trans (le_rel₂ hR inf_le_left) h.2)
      (hR.1.trans (le_rel₂ hR inf_le_right) h'.2)⟩

/-- Closure under `∨` (I4 in both directions; needed to see the set as a sublattice). -/
lemma BiImp.sup {a a' : α} {b b' : β} (h : BiImp R a b) (h' : BiImp R a' b') :
    BiImp R (a ⊔ a') (b ⊔ b') :=
  ⟨rel_sup hR.swap (hR.1.trans h.1 (le_rel₂ hR le_sup_left))
      (hR.1.trans h'.1 (le_rel₂ hR le_sup_right)),
    rel_sup hR (hR.1.trans h.2 (le_rel hR le_sup_left)) (hR.1.trans h'.2 (le_rel hR le_sup_right))⟩

/-- Closure under relative negation (I5 in both directions, then I4). -/
lemma BiImp.sdiff (hN : NegCons R) {a a' : α} {b b' : β} (h : BiImp R a b) (h' : BiImp R a' b') :
    BiImp R (aᶜ ⊓ a') (bᶜ ⊓ b') := by
  -- `¬λ ∧ λ' ⇒⋆ λ' ⇒⋆ η' ⇒⋆ tⱼ` and `η ⇒⋆ λ ⇒ ¬(¬λ ∧ λ')`, so I5 gives `¬λ ∧ λ' ⇒⋆ ¬η`.
  have h1 : R (inl ↑(aᶜ ⊓ a')) (inr ↑bᶜ) := hN.1.neg _ _
    (hR.1.trans (le_rel hR inf_le_right) (hR.1.trans h'.1 (le_rel₂ hR le_top)))
    (hR.1.trans h.2 (le_rel hR (by simp)))
  have h2 : R (inr ↑(bᶜ ⊓ b')) (inl ↑aᶜ) := hN.2.neg _ _
    (hR.1.trans (le_rel₂ hR inf_le_right) (hR.1.trans h'.2 (le_rel hR le_top)))
    (hR.1.trans h.1 (le_rel₂ hR (by simp)))
  exact ⟨rel_inf hR h1 (hR.1.trans (le_rel hR inf_le_right) h'.1),
    rel_inf hR.swap h2 (hR.1.trans (le_rel₂ hR inf_le_right) h'.2)⟩

end

/-! ### The common language -/

lemma isLUB_coe_image {α : Type*} [Preorder α] {s : Set α} {m : α} (hm : IsLUB s m) :
    IsLUB ((↑) '' s : Set (WithTop α)) ↑m :=
  ⟨by rintro _ ⟨a, ha, rfl⟩; exact WithTop.coe_le_coe.2 (hm.1 ha), fun u hu => by
    induction u using WithTop.recTopCoe with
    | top => exact le_top
    | coe u => exact WithTop.coe_le_coe.2 (hm.2 fun a ha => WithTop.coe_le_coe.1 (hu ⟨a, ha, rfl⟩))⟩

variable {α : Type u} {β : Type*} [CompleteBooleanAlgebra α] [BooleanAlgebra β]
  {T : TransOps α β} {R : XRel α β} (hR : CrossImp R) (h : Rep R T)
include hR h

/-- `λ̄ = ⋁ perfect` is perfectly translatable, with partner `T⁻₁₂ λ̄`. Only completeness of `L₁`
is used (the paper also takes `η̄ = ⋁ η_λ`, which needs `L₂` complete). -/
lemma sSup_perfect : sSup (perfect R) ∈ perfect R := by
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 (h.inn_coe_ne_top hR (sSup (perfect R)))
  refine ⟨c, ?_, (h.1.inner _ _).2 hc.le⟩
  -- I4 (ii) for `(2,1)` over `H = perfect`: each `λ ⇒⋆ η_λ ⇒ T⁻ λ̄ = c`.
  refine hR.2.sup (↑c) _ _ (isLUB_coe_image (isLUB_sSup _)) ?_
  rintro _ ⟨a, ⟨b, hab, hba⟩, rfl⟩
  refine hR.1.trans hab ((hR.ext₂ _ _).2 (hc ▸ (h.1.inner _ _).1 (hR.1.trans hba ?_)))
  exact (hR.1.ext _ _).2 (WithTop.coe_le_coe.2 (le_sSup ⟨b, hab, hba⟩))

/-- **Proposition 5**, second part: if `L₁` is complete and some `λ ≠ f₁` is perfectly
translatable, then `perfect R` with the inherited operations is a Boolean algebra `γ`, and the
inclusion `ε₁` and `ε₂ λ = η_λ` make it a common language (Definition 3: non-constant, as `γ` is
nontrivial, Boolean embeddings into `LL₁|_{⋁L}` and `LL₂|_{η_{⋁L}}`), with `ε₁ x ⇔⋆ ε₂ x`.
Closure under relative negation uses I5 (`hN`). -/
theorem prop5_common (hN : NegCons R) (hnt : ∃ a ∈ perfect R, a ≠ ⊥) :
    ∃ (γ : Type u) (_ : BooleanAlgebra γ) (ε₁ : RelEmb γ α) (ε₂ : RelEmb γ β),
      Nontrivial γ ∧ ∀ x, BiImp R (ε₁ x) (ε₂ x) := by
  classical
  let L := perfect R
  have hb : ⊥ ∈ L := ⟨⊥, biImp_bot hR⟩
  have hi : ∀ x ∈ L, ∀ y ∈ L, x ⊓ y ∈ L := fun _ ⟨_, hx⟩ _ ⟨_, hy⟩ => ⟨_, hx.inf hR hy⟩
  have hs : ∀ x ∈ L, ∀ y ∈ L, x ⊔ y ∈ L := fun _ ⟨_, hx⟩ _ ⟨_, hy⟩ => ⟨_, hx.sup hR hy⟩
  have hd : ∀ x ∈ L, ∀ y ∈ L, x \ y ∈ L := fun _ ⟨_, hx⟩ _ ⟨_, hy⟩ => by
    rw [sdiff_eq, inf_comm]; exact ⟨_, hy.sdiff hR hN hx⟩
  -- `L` with the inherited `⊔, ⊓, ⊥, \` and top `⋁L` is a Boolean algebra
  let _ : Max L := ⟨fun x y => ⟨x ⊔ y, hs _ x.2 _ y.2⟩⟩
  let _ : Min L := ⟨fun x y => ⟨x ⊓ y, hi _ x.2 _ y.2⟩⟩
  let _ : Bot L := ⟨⟨⊥, hb⟩⟩
  let _ : SDiff L := ⟨fun x y => ⟨x \ y, hd _ x.2 _ y.2⟩⟩
  let _ : GeneralizedBooleanAlgebra L := Subtype.val_injective.generalizedBooleanAlgebra _
    Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun _ _ => rfl)
  let _ : OrderTop L := { top := ⟨sSup L, sSup_perfect hR h⟩, le_top := fun x => le_sSup x.2 }
  let _ : BooleanAlgebra L := GeneralizedBooleanAlgebra.toBooleanAlgebra
  -- the inclusion preserves relative negation: `(⋁L \ x) ⊓ y = ¬x ⊓ y` as `y ⇒ ⋁L`
  have hval : ∀ x y : L, ((xᶜ ⊓ y : L) : α) = (↑x)ᶜ ⊓ ↑y := fun x y => by
    change (sSup L \ ↑x) ⊓ ↑y = _
    rw [sdiff_eq, inf_comm (sSup L), inf_assoc, inf_eq_right.2 (le_sSup y.2)]
  -- `ε₂ λ = η_λ`
  let ε₂ : L → β := fun x => Classical.choose x.2
  have hε₂ : ∀ x : L, BiImp R x (ε₂ x) := fun x => Classical.choose_spec x.2
  refine ⟨L, inferInstance, RelEmb.ofInfSdiff Subtype.val (fun _ _ => rfl) hval Subtype.val_injective,
    RelEmb.ofInfSdiff ε₂ (fun x y => ((hε₂ x).inf hR (hε₂ y)).unique hR (hε₂ (x ⊓ y)) |>.symm)
      (fun x y => ?_) (fun x y he => Subtype.ext ((hε₂ x).inj hR (he ▸ hε₂ y))), ?_, hε₂⟩
  · exact ((hε₂ x).sdiff hR hN (hε₂ y)).unique hR (by rw [← hval]; exact hε₂ (xᶜ ⊓ y)) |>.symm
  · obtain ⟨a, ha, hne⟩ := hnt
    exact ⟨⟨a, ha⟩, ⊥, fun he => hne (congrArg Subtype.val he)⟩

end Common


/-! # Appendix: eliciting `⇒⋆` from preferences (Definition 5, Lemmas 4–6, Proposition 6)

A bet `1_λ0` on `λ ∈ LSᵢ` is identified with `λ`; `1_∗` is `⊤`.
`P.pref₁ η λ λ'` means `1_λ0 ≿¹_η 1_λ'0` (agent 1, informed that `η ∈ LS₂` is true), and
`P.pref₂` is agent 2's family. As before, axioms are stated for agent `i = 1` and applied to
`P.swap` for agent `2`.
-/

section Elicitation
variable {α β : Type*} [BooleanAlgebra α] [BooleanAlgebra β]

/-- Two families of preferences `(≿¹_η)_{η ∈ LS₂}` and `(≿²_λ)_{λ ∈ LS₁}` over bets. -/
structure Prefs (α β : Type*) where
  pref₁ : WithTop β → WithTop α → WithTop α → Prop
  pref₂ : WithTop α → WithTop β → WithTop β → Prop

namespace Prefs

variable (P : Prefs α β)

def swap : Prefs β α := ⟨P.pref₂, P.pref₁⟩

@[simp] lemma swap_swap : P.swap.swap = P := rfl

/-- Indifference `1_λ0 ∼¹_η 1_λ'0`. -/
def ind (η : WithTop β) (x x' : WithTop α) : Prop := P.pref₁ η x x' ∧ P.pref₁ η x' x

/-- `1_λ0 ∼¹_η 1_∗`: the bet on `λ` pays for sure given `η`. -/
def sure (η : WithTop β) (x : WithTop α) : Prop := P.ind η x ⊤

/-- **Definition 5**: the cross-language implication derived from the preferences. -/
def toRel : XRel α β
  | inl x, inl x' => x ≤ x'
  | inr y, inr y' => y ≤ y'
  | inr y, inl x => P.sure y x
  | inl x, inr y => P.swap.sure x y

lemma swapRel_toRel : swapRel P.toRel = P.swap.toRel := by
  funext x y; cases x <;> cases y <;> rfl

/-- P1–P4 for agent `1`. (P1 asks for a preorder; the paper says "partial order".) -/
structure Basic : Prop where
  /-- P1 -/
  refl : ∀ η x, P.pref₁ η x x
  /-- P1 -/
  trans : ∀ {η x x' x''}, P.pref₁ η x x' → P.pref₁ η x' x'' → P.pref₁ η x x''
  /-- P2 -/
  mono : ∀ η {x x'}, x ≤ x' → P.pref₁ η x' x
  /-- P2, strict part at `η = ∗` -/
  strict : ∀ {x x'}, x < x' → ¬ P.pref₁ ⊤ x x'
  /-- P3 (Information monotonicity) -/
  info : ∀ {η η' x x'}, x ≤ x' → η ≤ η' → P.ind η' x x' → P.ind η x x'
  /-- P4 (Cross-language transitivity) -/
  cross : ∀ {η η' x}, P.swap.sure x η' → P.sure η x → η ≤ η'

/-- P5–P7 for `(i, j) = (1, 2)`. As with I4, meets and joins in P6 are taken in `LS`: with
`H = ∅` and the meet taken in `LLᵢ`, P6 (i) would force `η ⇒⋆ tᵢ` for every `η`. -/
structure Extra : Prop where
  /-- P5 (Bound consistency) -/
  bound : ∀ a : α, P.sure ⊥ a
  /-- P6 (i) (Connective consistency) -/
  conn_inf : ∀ η (H : Set (WithTop α)) m, IsGLB H m → (∀ x ∈ H, P.sure η x) → P.sure η m
  /-- P6 (ii) (Connective consistency) -/
  conn_sup : ∀ η (H : Set (WithTop α)) m, IsLUB H m → (∀ x ∈ H, P.swap.sure x η) →
    P.swap.sure m η
  /-- P7 (Negation consistency) -/
  neg : ∀ (a : α) (b : β), P.swap.sure a (⊤ : β) → P.sure b (aᶜ : α) → P.swap.sure a (bᶜ : β)

/-- P1–P7 for both agents. -/
def Axioms : Prop := P.Basic ∧ P.swap.Basic ∧ P.Extra ∧ P.swap.Extra

variable {P}

/-- **Lemma 6**: `λ ∼_η ∗` iff `λ' ∼_η ∗` for all `λ' ⇐ λ` (by P2 and transitivity). -/
lemma Basic.sure_iff (h : P.Basic) {η x} : P.sure η x ↔ ∀ x', x ≤ x' → P.sure η x' :=
  ⟨fun hx _ hxx' => ⟨h.trans (h.mono η hxx') hx.1, h.mono η le_top⟩, fun H => H x le_rfl⟩

/-- **Lemma 5** (i), for nonempty `H` (for `H = ∅` it is false): from P3. -/
lemma Basic.lemma5_i (h : P.swap.Basic) {η : WithTop β} {H : Set (WithTop α)} {m} (hm : IsGLB H m) (hne : H.Nonempty)
    (hH : ∀ x ∈ H, P.swap.sure x η) : P.swap.sure m η :=
  let ⟨x, hx⟩ := hne; h.info le_top (hm.1 hx) (hH x hx)

/-- **Lemma 5** (ii), for nonempty `H`: from P2 (Lemma 6). Lemma 5 is not used elsewhere. -/
lemma Basic.lemma5_ii (h : P.Basic) {η : WithTop β} {H : Set (WithTop α)} {m} (hm : IsLUB H m) (hne : H.Nonempty)
    (hH : ∀ x ∈ H, P.sure η x) : P.sure η m :=
  let ⟨x, hx⟩ := hne; h.sure_iff.1 (hH x hx) m (hm.1 hx)

/-- **Lemma 4**: under P1–P4, `⇒⋆` is transitive (reflexivity is P1 / `le_rfl`). The paper's
three cases plus their mirror images; case (i) is P3 directly, case (ii) is Lemma 6, and
case (iii) is P4. -/
lemma lemma4 (h₁ : P.Basic) (h₂ : P.swap.Basic) {x y z} :
    P.toRel x y → P.toRel y z → P.toRel x z := by
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;> simp only [toRel]
  · exact le_trans
  · exact fun hxy hyz => h₂.info le_top hxy hyz     -- (i)
  · exact fun hxy hyz => h₂.cross hyz hxy             -- (iii)
  · exact fun hxy hyz => h₂.sure_iff.1 hxy z hyz      -- (ii)
  · exact fun hxy hyz => h₁.sure_iff.1 hxy z hyz      -- (ii), mirrored
  · exact fun hxy hyz => h₁.cross hyz hxy             -- (iii), mirrored
  · exact fun hxy hyz => h₁.info le_top hxy hyz      -- (i), mirrored
  · exact le_trans

lemma postulates_toRel (h : P.Axioms) : Postulates P.toRel where
  ext _ _ := Iff.rfl
  trans := lemma4 h.1 h.2.1
  bot := by simpa [toRel] using h.2.2.2.bound ⊥
  top := ⟨h.2.1.refl _ _, h.2.1.refl _ _⟩
  inf := h.2.2.2.conn_inf
  sup := h.2.2.2.conn_sup

lemma negCons₁₂_toRel (h : P.Axioms) : NegCons₁₂ P.toRel := ⟨h.2.2.1.neg⟩

/-- **Proposition 6** (⇒): P1–P7 imply I1–I5 for the relation of Definition 5. -/
theorem prop6_1 (h : P.Axioms) : CrossImp P.toRel ∧ NegCons P.toRel :=
  ⟨⟨postulates_toRel h, by
    rw [swapRel_toRel]; exact postulates_toRel ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩⟩,
    ⟨negCons₁₂_toRel h, by
    rw [swapRel_toRel]; exact negCons₁₂_toRel ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩⟩⟩

/-! ### Proposition 6 (⇐) -/

/-- The minimally complete preferences induced by `⇒⋆`: `1_λ0 ≿_η 1_λ'0` iff `λ' ⇒ λ` or
`η ⇒⋆ λ` (the bet on `λ` is sure given `η`).

The paper defines `≻_η` and `∼_η` separately; its `∼_η` relates `λ` to `λ'` when
`λ' ⇒ λ, λ' ≠ λ` and `η ⇒⋆ λ'`, but not `λ'` to `λ`, so it is not the symmetric part of any
preference. Defining the weak preference as here gives exactly the intended `≻_η` and `∼_η`
on comparable pairs. -/
def ofRel (R : XRel α β) : Prefs α β :=
  ⟨fun η x x' => x' ≤ x ∨ R (inr η) (inl x), fun η y y' => y' ≤ y ∨ R (inl η) (inr y)⟩

lemma ofRel_swap (R : XRel α β) : (ofRel R).swap = ofRel (swapRel R) := rfl

variable {R : XRel α β} (hR : CrossImp R)
include hR

lemma sure_ofRel {η x} : (ofRel R).sure η x ↔ R (inr η) (inl x) := by
  simp only [sure, ind, ofRel, le_top, true_or, and_true, top_le_iff]
  refine ⟨fun h => h.elim ?_ id, Or.inr⟩
  rintro rfl
  exact hR.1.trans ((hR.ext₂ _ _).2 le_top) (show R (inr ⊤) (inl ⊤) from hR.2.top)

lemma basic_ofRel : (ofRel R).Basic where
  refl _ _ := Or.inl le_rfl
  trans := by
    rintro η x x' x'' (h | h) (h' | h')
    exacts [Or.inl (h'.trans h), Or.inr (hR.1.trans h' ((hR.1.ext _ _).2 h)), Or.inr h, Or.inr h]
  mono _ _ _ h := Or.inl h
  strict := by
    rintro x x' hlt (h | h)
    · exact hlt.not_ge h
    · obtain rfl : x = ⊤ := by
        by_contra hx
        obtain ⟨a, rfl⟩ := WithTop.ne_top_iff_exists.1 hx
        exact hR.not_top_coe a (hR.1.trans hR.1.top h)
      exact not_top_lt hlt
  info := by
    rintro η η' x x' hx hη ⟨h | h, -⟩
    · exact ⟨Or.inl h, Or.inl hx⟩
    · exact ⟨Or.inr (hR.1.trans ((hR.ext₂ _ _).2 hη) h), Or.inl hx⟩
  cross h h' := by
    rw [ofRel_swap, sure_ofRel hR.swap] at h; rw [sure_ofRel hR] at h'
    exact (hR.ext₂ _ _).1 (hR.1.trans h' (by simpa [swapRel] using h))

lemma extra_ofRel (hN : NegCons₁₂ R) : (ofRel R).Extra where
  bound a := (sure_ofRel hR).2 (hR.1.trans (show R (inr ⊥) (inl ⊥) from hR.2.bot)
    ((hR.1.ext _ _).2 bot_le))
  conn_inf η H m hm hH := (sure_ofRel hR).2 (hR.2.inf η H m hm fun x hx => (sure_ofRel hR).1 (hH x hx))
  conn_sup η H m hm hH := by
    simp only [ofRel_swap, sure_ofRel hR.swap] at *
    exact hR.2.sup η H m hm hH
  neg a b h1 h2 := by
    simp only [ofRel_swap, sure_ofRel hR.swap, sure_ofRel hR] at *
    exact hN.neg a b h1 h2

/-- **Proposition 6** (⇐): if `⇒⋆` satisfies I1–I5, the preferences `ofRel ⇒⋆` satisfy P1–P7
and induce `⇒⋆` via Definition 5. -/
theorem prop6_2 (hN : NegCons R) : (ofRel R).Axioms ∧ (ofRel R).toRel = R := by
  refine ⟨⟨basic_ofRel hR, ?_, extra_ofRel hR hN.1, ?_⟩, ?_⟩
  · rw [ofRel_swap]; exact basic_ofRel hR.swap
  · rw [ofRel_swap]; exact extra_ofRel hR.swap hN.2
  · funext x y
    cases x <;> cases y <;> simp only [toRel]
    · exact propext (hR.1.ext _ _).symm
    · rw [ofRel_swap, sure_ofRel hR.swap]; rfl
    · rw [sure_ofRel hR]
    · exact propext (hR.ext₂ _ _).symm

end Prefs

end Elicitation


/-! # Axiom audit: only `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`) -/

open TransOps in
#print axioms prop1_i
open TransOps in
#print axioms prop1_ii
open TransOps in
#print axioms theorem2
open TransOps in
#print axioms theorem2_formula
#print axioms prop3
#print axioms theorem4
#print axioms prop5_sets
#print axioms prop5_common
#print axioms Prefs.prop6_1
#print axioms Prefs.prop6_2
#print axioms Prefs.lemma4
#print axioms RelEmb.exists_iff
#print axioms nonconst_not_enough
