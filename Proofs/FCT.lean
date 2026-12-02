import Mathlib.Order.Zorn
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Antisymmetrization
import Mathlib.Tactic.Push
-- (checked with Lean 4.24.0 / Mathlib v4.24.0; `import Mathlib` should work equally well)

/-!
# Formalization of the results in `FCT-TE.tex`

Label references (`thm:...`, `lem:...`, `cor:...`) are to the tex file; the numbers
(Theorem 3, Lemma 9, ...) are those of the compiled PDF.  Axioms are cited by name (C, D, N,
DC-A, DC-B, BS), as in the PDF.

Conventions.
* `K L` is the type of *contingencies*: nonempty sets of statements.  Union / inclusion of
  contingencies is written `Φ ⊔ Ψ` / `Φ ≤ Ψ` (this makes `K L` a semilattice).
* A preference `R` on bets is identified with a relation on `K L` (the bet `b_Φ` is named `Φ`).
* `r` is a generic preorder (the tex's `𝐑`), used in the filter-theoretic part.
-/

open Set Function

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option linter.overlappingInstances false

namespace FCT

/-! ## Part A. Taxonomy of filters  (tex §"Proofs", "Preliminaries: Taxonomy of Filters") -/

section Filters

variable {X : Type*} (r : X → X → Prop)

/-- `x` is *null* (Definition 2, `def:NullDis`, for `r = Imp`): `x R y` for all `y`. -/
def Null (x : X) : Prop := ∀ y, r x y

/-- `x` and `y` are *disjoint* (Definition 2, `def:NullDis`, for `r = Imp`): only null elements lie below both. -/
def Disj (x y : X) : Prop := ∀ z, r z x → r z y → Null r z

/-- `j` is a join of `x` and `y`. -/
def IsJoin (x y j : X) : Prop := ∀ z, r x z ∧ r y z ↔ r j z

/-- A *filter*: nonempty up-set, directed downwards. -/
structure IsFilter (f : Set X) : Prop where
  nonempty : f.Nonempty
  up : ∀ x ∈ f, ∀ y, r x y → y ∈ f
  directed : ∀ x ∈ f, ∀ y ∈ f, ∃ z ∈ f, r z x ∧ r z y

/-- An *ideal* is the dual notion: a filter for the reversed relation. -/
abbrev IsIdeal : Set X → Prop := IsFilter (flip r)

/-- A *proper* filter (the tex's `𝔉(R,X)`): contains no null element. -/
def IsPFilter (f : Set X) : Prop := IsFilter r f ∧ ∀ x ∈ f, ¬ Null r x

/-- *Irreducible* proper filter (eq. `eq:irr`). -/
def IsIrred (f : Set X) : Prop :=
  IsPFilter r f ∧ ∀ G : Set (Set X), G.Nonempty → (∀ g ∈ G, IsPFilter r g) → ⋂₀ G = f → f ∈ G

/-- *Prime* proper filter. -/
def IsPrime (f : Set X) : Prop :=
  IsPFilter r f ∧ ∀ x y j, IsJoin r x y j → j ∈ f → x ∈ f ∨ y ∈ f

/-- A family of filters *separates points*. -/
def Separates (G : Set (Set X)) : Prop := ∀ x y, ¬ r y x → ∃ g ∈ G, y ∈ g ∧ x ∉ g

/-- A family of filters *strongly separates points*. -/
def StrongSep (G : Set (Set X)) : Prop :=
  ∀ f, IsPFilter r f → ∀ x, x ∉ f → ∃ g ∈ G, f ⊆ g ∧ x ∉ g

/-- `r` is *articulate* (it has joins, and ...). -/
def Artic : Prop :=
  (∀ x y, ∃ j, IsJoin r x y j) ∧
  ∀ x y j z, IsJoin r x y j → r z j → r z x ∨ r z y ∨ ∃ x' y', r x' x ∧ r y' y ∧ IsJoin r x' y' z

/-- `r` has finitely many equivalence classes. -/
def FinGen : Prop := (range fun x : X => {y | r x y ∧ r y x}).Finite

variable {r}

/-- Unions of nonempty chains of filters are filters (so also for ideals). -/
theorem IsFilter.sUnion {c : Set (Set X)} (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty)
    (h : ∀ g ∈ c, IsFilter r g) : IsFilter r (⋃₀ c) where
  nonempty := let ⟨g, hg⟩ := hne; (h g hg).nonempty.mono (subset_sUnion_of_mem hg)
  up := by
    rintro x ⟨g, hg, hx⟩ y hxy
    exact ⟨g, hg, (h g hg).up x hx y hxy⟩
  directed := by
    rintro x ⟨g, hg, hx⟩ y ⟨g', hg', hy⟩
    rcases hc.total hg hg' with hgg | hgg
    · obtain ⟨z, hz, h1, h2⟩ := (h g' hg').directed x (hgg hx) y hy
      exact ⟨z, ⟨g', hg', hz⟩, h1, h2⟩
    · obtain ⟨z, hz, h1, h2⟩ := (h g hg).directed x hx y (hgg hy)
      exact ⟨z, ⟨g, hg, hz⟩, h1, h2⟩

/-- Strong separation implies separation (use the principal filter of `y`). -/
theorem StrongSep.separates [IsPreorder X r] {G : Set (Set X)} (h : StrongSep r G) :
    Separates r G := by
  intro x y hyx
  have hy : IsPFilter r {z | r y z} :=
    ⟨⟨⟨y, refl_of r y⟩, fun _ hz _ hzw => trans_of r hz hzw,
      fun a ha b hb => ⟨y, refl_of r y, ha, hb⟩⟩,
     fun z hz hnull => hyx (trans_of r hz (hnull x))⟩
  obtain ⟨g, hg, hsub, hx⟩ := h _ hy x hyx
  exact ⟨g, hg, hsub (refl_of r y), hx⟩

/-- **Lemma 9 (`lem:sepoints`)** (irreducible part): irreducible filters strongly separate points. -/
theorem sepoints_irred [IsPreorder X r] : StrongSep r {g | IsIrred r g} := by
  intro f hf x hx
  -- Zorn: a maximal proper filter above `f` avoiding `x`
  have chain : ∀ c ⊆ {g | IsPFilter r g ∧ x ∉ g}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {g | IsPFilter r g ∧ x ∉ g}, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc hne
    refine ⟨⋃₀ c, ⟨⟨IsFilter.sUnion hc hne fun g hg => (hcS hg).1.1, ?_⟩, ?_⟩,
      fun s hs => subset_sUnion_of_mem hs⟩
    · rintro y ⟨g, hg, hy⟩ hnull
      exact (hcS hg).1.2 y hy hnull
    · rintro ⟨g, hg, hxg⟩
      exact (hcS hg).2 hxg
  obtain ⟨g, hfg, hg⟩ := zorn_subset_nonempty _ chain f ⟨hf, hx⟩
  refine ⟨g, ⟨hg.prop.1, fun G _ hG hGg => ?_⟩, hfg, hg.prop.2⟩
  -- irreducibility: otherwise every member of `G` strictly contains `g`, hence contains `x`
  by_contra hgG
  apply hg.prop.2
  rw [← hGg]
  intro g' hg'
  by_contra hxg'
  have hsub : g ⊆ g' := hGg ▸ sInter_subset_of_mem hg'
  have heq : g = g' := Subset.antisymm hsub (hg.2 ⟨hG g' hg', hxg'⟩ hsub)
  exact hgG (heq ▸ hg')

/-- **Lemma 9 (`lem:sepoints`)** (prime part): if `r` is articulate, prime filters strongly separate
points.  Proof as in the tex: take a maximal ideal `I` containing `x` and missing `f`, and put
`f* = X \ I`. -/
theorem sepoints_prime [IsPreorder X r] (hA : Artic r) : StrongSep r {g | IsPrime r g} := by
  intro f hf x hx
  let J : Set (Set X) := {I | IsIdeal r I ∧ x ∈ I ∧ ∀ z ∈ I, z ∉ f}
  have chain : ∀ c ⊆ J, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ J, ∀ s ∈ c, s ⊆ ub := by
    intro c hcJ hc hne
    obtain ⟨I, hI⟩ := hne
    exact ⟨⋃₀ c, ⟨IsFilter.sUnion hc ⟨I, hI⟩ fun g hg => (hcJ hg).1, ⟨I, hI, (hcJ hI).2.1⟩,
      by rintro z ⟨g, hg, hz⟩; exact (hcJ hg).2.2 z hz⟩, fun s hs => subset_sUnion_of_mem hs⟩
  have hx₀ : {z | r z x} ∈ J :=
    ⟨⟨⟨x, refl_of r x⟩, fun y hy z hzy => trans_of r hzy hy,
      fun a ha b hb => ⟨x, refl_of r x, ha, hb⟩⟩,
     refl_of r x, fun z hz hzf => hx (hf.1.up z hzf x hz)⟩
  obtain ⟨I, -, hI⟩ := zorn_subset_nonempty J chain _ hx₀
  obtain ⟨hIid, hxI, hIf⟩ := hI.prop
  -- `I` is closed under joins
  have hjoin : ∀ p ∈ I, ∀ q ∈ I, ∀ j, IsJoin r p q j → j ∈ I := by
    intro p hp q hq j hj
    obtain ⟨c, hc, hpc, hqc⟩ := hIid.directed p hp q hq
    exact hIid.up c hc j ((hj c).1 ⟨hpc, hqc⟩)
  -- Key step (used twice): if `w ∉ I` lies below
  -- `i ⊔ a` with `i ∈ I`, then some `q ∉ I` lies below both `a` and `w`.
  have step : ∀ w, w ∉ I → ∀ i ∈ I, ∀ a j, IsJoin r i a j → r w j →
      ∃ q, r q a ∧ r q w ∧ q ∉ I := by
    intro w hw i hi a j hj hwj
    rcases hA.2 i a j w hj hwj with h | h | ⟨i', a', hi', ha', hjw⟩
    · exact absurd (hIid.up i hi w h) hw
    · exact ⟨w, h, refl_of r w, hw⟩
    · refine ⟨a', ha', ((hjw w).2 (refl_of r w)).2, fun ha'I => hw (hjoin i' ?_ a' ha'I w hjw)⟩
      exact hIid.up i hi i' hi'
  -- maximality of `I`: for `a ∉ I`, the ideal generated by `I` and `a` meets `f`
  have gen : ∀ a, a ∉ I → ∃ u ∈ f, ∃ i ∈ I, ∃ j, IsJoin r i a j ∧ r u j := by
    intro a ha
    by_contra hcon
    push Not at hcon
    let Ia : Set X := {z | ∃ i ∈ I, ∃ j, IsJoin r i a j ∧ r z j}
    obtain ⟨i₀, hi₀⟩ := hIid.nonempty
    have haIa : a ∈ Ia := by
      obtain ⟨j, hj⟩ := hA.1 i₀ a
      exact ⟨i₀, hi₀, j, hj, ((hj j).2 (refl_of r j)).2⟩
    have hsub : I ⊆ Ia := fun i hi => by
      obtain ⟨j, hj⟩ := hA.1 i a
      exact ⟨i, hi, j, hj, ((hj j).2 (refl_of r j)).1⟩
    have hIa : IsIdeal r Ia := by
      refine ⟨⟨a, haIa⟩, ?_, ?_⟩
      · rintro y ⟨i, hi, j, hj, hyj⟩ z hzy
        exact ⟨i, hi, j, hj, trans_of r hzy hyj⟩
      · rintro y ⟨i₁, hi₁, j₁, hj₁, hy⟩ z ⟨i₂, hi₂, j₂, hj₂, hz⟩
        obtain ⟨i, hi, h1, h2⟩ := hIid.directed i₁ hi₁ i₂ hi₂
        obtain ⟨j, hj⟩ := hA.1 i a
        have e := (hj j).2 (refl_of r j)
        exact ⟨j, ⟨i, hi, j, hj, refl_of r j⟩,
          trans_of r hy ((hj₁ j).1 ⟨trans_of r h1 e.1, e.2⟩),
          trans_of r hz ((hj₂ j).1 ⟨trans_of r h2 e.1, e.2⟩)⟩
    have hIaJ : Ia ∈ J :=
      ⟨hIa, hsub hxI, by rintro z ⟨i, hi, j, hj, hzj⟩ hzf; exact hcon z hzf i hi j hj hzj⟩
    exact ha (hI.2 hIaJ hsub haIa)
  -- `X \ I` is directed
  have dir : ∀ a, a ∉ I → ∀ b, b ∉ I → ∃ d, r d a ∧ r d b ∧ d ∉ I := by
    intro a ha b hb
    obtain ⟨u, hu, i₁, hi₁, j₁, hj₁, hu₁⟩ := gen a ha
    obtain ⟨v, hv, i₂, hi₂, j₂, hj₂, hv₂⟩ := gen b hb
    obtain ⟨w, hw, hwu, hwv⟩ := hf.1.directed u hu v hv
    obtain ⟨i, hi, h1, h2⟩ := hIid.directed i₁ hi₁ i₂ hi₂
    obtain ⟨ja, hja⟩ := hA.1 i a
    obtain ⟨jb, hjb⟩ := hA.1 i b
    have ea := (hja ja).2 (refl_of r ja)
    have eb := (hjb jb).2 (refl_of r jb)
    have hwa : r w ja :=
      trans_of r hwu (trans_of r hu₁ ((hj₁ ja).1 ⟨trans_of r h1 ea.1, ea.2⟩))
    have hwb : r w jb :=
      trans_of r hwv (trans_of r hv₂ ((hj₂ jb).1 ⟨trans_of r h2 eb.1, eb.2⟩))
    obtain ⟨q₁, hq₁a, hq₁w, hq₁⟩ := step w (fun h => hIf w h hw) i hi a ja hja hwa
    obtain ⟨q₂, hq₂b, hq₂q, hq₂⟩ := step q₁ hq₁ i hi b jb hjb (trans_of r hq₁w hwb)
    exact ⟨q₂, trans_of r hq₂q hq₁a, hq₂b, hq₂⟩
  refine ⟨{z | z ∉ I}, ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩, fun z hz hzI => hIf z hzI hz, fun h => h hxI⟩
  · obtain ⟨z, hz⟩ := hf.1.nonempty
    exact ⟨z, fun h => hIf z h hz⟩
  · exact fun y hy z hyz hzI => hy (hIid.up z hzI y hyz)
  · intro a ha b hb
    obtain ⟨d, h1, h2, h3⟩ := dir a ha b hb
    exact ⟨d, h3, h1, h2⟩
  · intro z hz hnull
    obtain ⟨i, hi⟩ := hIid.nonempty
    exact hz (hIid.up i hi z (hnull i))
  · intro a b j hj hjI
    by_contra h
    rw [not_or] at h
    exact hjI (hjoin a (not_not.1 h.1) b (not_not.1 h.2) j hj)

/-- Auxiliary to Lemma 8 (`lem:minimal`): if `r` has finitely many classes, any family `F` that is constant on classes has finite
range. -/
theorem FinGen.finite_range {Y : Type*} [IsPreorder X r] (hfin : FinGen r) {F : X → Set Y}
    (hF : ∀ x y, r x y → r y x → F x = F y) : (range F).Finite := by
  refine (hfin.image fun c => ⋃ y ∈ c, F y).subset ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨_, ⟨a, rfl⟩, ?_⟩
  ext z
  simp only [mem_iUnion, mem_ofPred_eq]
  refine ⟨fun ⟨y, ⟨h1, h2⟩, hz⟩ => by rwa [hF a y h1 h2], fun hz => ⟨a, ⟨refl_of r a, refl_of r a⟩, hz⟩⟩

/-- **Lemma 8** (`lem:minimal`), first part: with finitely many `r`-classes, every nonempty set has an `r'`-minimal element, for any
preorder `r'` whose equivalence contains that of `r`. -/
theorem exists_min {r' : X → X → Prop} [IsPreorder X r] [IsPreorder X r'] (hfin : FinGen r)
    (hrr' : ∀ x y, r x y → r y x → r' x y) {A : Set X} (hA : A.Nonempty) :
    ∃ a ∈ A, ∀ b ∈ A, r' b a → r' a b := by
  have hD : (range fun a => {y | r' y a}).Finite := hfin.finite_range fun x y h h' => by
    ext z
    exact ⟨fun hz => trans_of r' hz (hrr' x y h h'), fun hz => trans_of r' hz (hrr' y x h' h)⟩
  obtain ⟨a, ha, hmin⟩ := Set.Finite.exists_minimalFor' (fun a => {y | r' y a}) A
    (hD.subset (image_subset_range _ _)) hA
  exact ⟨a, ha, fun b hb hba => hmin hb (fun z hz => trans_of r' hz hba) (refl_of r' a)⟩

/-- **Lemma 8** (`lem:minimal`), second part: with finitely many classes, every proper filter is principal. -/
theorem IsPFilter.principal [IsPreorder X r] (hfin : FinGen r) {f : Set X} (hf : IsPFilter r f) :
    ∃ a ∈ f, f = {y | r a y} := by
  obtain ⟨a, ha, hmin⟩ := exists_min (r' := r) hfin (fun _ _ h _ => h) hf.1.nonempty
  refine ⟨a, ha, Subset.antisymm (fun y hy => ?_) fun y hy => hf.1.up a ha y hy⟩
  obtain ⟨z, hz, hza, hzy⟩ := hf.1.directed a ha y hy
  exact trans_of r (hmin z hz hza) hzy

end Filters

/-! ## Part B. Subjective implication and interpretations  (tex §2) -/

section Implication

variable {L : Type*}

/-- Contingencies: nonempty sets of statements. -/
abbrev K (L : Type*) := {Φ : Set L // Φ.Nonempty}

/-- `Φ ⊔ Ψ` is the union of contingencies and `Φ ≤ Ψ` is inclusion. -/
instance : SemilatticeSup (K L) :=
  Subtype.semilatticeSup fun _ _ hx _ => hx.mono subset_union_left

-- A preference `R` over bets (the bet on `Φ` is named `Φ`).
variable (R : K L → K L → Prop) [IsPreorder (K L) R]

/-- **Definition 1 (`def:si`).**  `Φ` implies `Ψ`: for every `Ψ' ⊇ Ψ`, `b_Ψ' ∼ b_{Φ ∪ Ψ'}`. -/
def Imp (Φ Ψ : K L) : Prop := ∀ Ψ', Ψ ≤ Ψ' → AntisymmRel R Ψ' (Φ ⊔ Ψ')

/-- **Lemma 10 (`lem:weakorder`).**  `Imp` is a preorder. -/
instance : IsPreorder (K L) (Imp R) where
  refl Φ Ψ' h := by rw [sup_eq_right.2 h]
  trans Φ Ψ Λ h₁ h₂ Λ' hΛ' := by
    have e₁ := h₂ Λ' hΛ'                                    -- Λ' ∼ Ψ ∪ Λ'
    have e₂ := h₁ (Ψ ⊔ Λ') le_sup_left                       -- Ψ ∪ Λ' ∼ Φ ∪ (Ψ ∪ Λ')
    have e₃ := (h₂ (Φ ⊔ Λ') (le_sup_of_le_right hΛ')).symm   -- Ψ ∪ (Φ ∪ Λ') ∼ Φ ∪ Λ'
    rw [sup_left_comm] at e₂
    exact e₁.trans (e₂.trans e₃)

/-- **Lemma 11 (`lem:subsetorder`) (i).** -/
theorem imp_of_le {Φ Ψ : K L} (h : Φ ≤ Ψ) : Imp R Φ Ψ := fun Ψ' hΨ' => by
  rw [sup_eq_right.2 (h.trans hΨ')]

/-- **Lemma 11 (`lem:subsetorder`) (ii).** -/
theorem imp_sup {Φ Λ Ψ : K L} : Imp R Φ Ψ ∧ Imp R Λ Ψ ↔ Imp R (Φ ⊔ Λ) Ψ := by
  refine ⟨fun ⟨h₁, h₂⟩ Ψ' hΨ' => ?_, fun h => ⟨trans_of (Imp R) (imp_of_le R le_sup_left) h,
    trans_of (Imp R) (imp_of_le R le_sup_right) h⟩⟩
  have e₁ := h₁ Ψ' hΨ'                                      -- Ψ' ∼ Φ ∪ Ψ'
  have e₂ := h₂ (Φ ⊔ Ψ') (le_sup_of_le_right hΨ')           -- Φ ∪ Ψ' ∼ Λ ∪ (Φ ∪ Ψ')
  rw [sup_left_comm, ← sup_assoc] at e₂                      -- ... = (Φ ∪ Λ) ∪ Ψ'
  exact e₁.trans e₂

/-- Consequence of `imp_sup`: `Φ ∪ Λ` is a join of `Φ` and `Λ` for `Imp`. -/
theorem isJoin_sup (Φ Λ : K L) : IsJoin (Imp R) Φ Λ (Φ ⊔ Λ) := fun _ => imp_sup R

/-- Truth assignment of a state-space `W ⊆ 2^𝒦`. -/
def t (W : Set (Set (K L))) (Φ : K L) : Set (Set (K L)) := {w | w ∈ W ∧ Φ ∈ w}

/-- **Definition 3** (interpretation) of `R`: a state-space `W` of nonempty sets of
contingencies satisfying (F1)–(F3). -/
structure IsInterp (W : Set (Set (K L))) : Prop where
  nonempty : ∀ w ∈ W, w.Nonempty
  f1 : ∀ Φ Ψ, t W Φ ⊆ t W Ψ ↔ Imp R Φ Ψ
  f2 : ∀ Φ, t W Φ = ∅ ↔ Null (Imp R) Φ
  f3 : ∀ Φ Ψ, ∀ w ∈ t W Φ ∩ t W Ψ, ∃ Γ, w ∈ t W Γ ∧ Imp R Γ Φ ∧ Imp R Γ Ψ

/-- **Lemma 12 (`lem:statesarefilters`).**  `W` interprets `R` iff `W` consists of proper
`Imp`-filters and separates points. -/
theorem isInterp_iff {W : Set (Set (K L))} :
    IsInterp R W ↔ (∀ w ∈ W, IsPFilter (Imp R) w) ∧ Separates (Imp R) W := by
  constructor
  · intro h
    refine ⟨fun w hw => ⟨⟨h.nonempty w hw, ?_, ?_⟩, ?_⟩, ?_⟩
    · exact fun Φ hΦ Ψ hΦΨ => ((h.f1 Φ Ψ).2 hΦΨ ⟨hw, hΦ⟩).2                    -- (F1) ⇐
    · intro Φ hΦ Ψ hΨ                                                             -- (F3)
      obtain ⟨Γ, hΓ, h₁, h₂⟩ := h.f3 Φ Ψ w ⟨⟨hw, hΦ⟩, ⟨hw, hΨ⟩⟩
      exact ⟨Γ, hΓ.2, h₁, h₂⟩
    · exact fun Φ hΦ hnull =>                                                      -- (F2)
        (eq_empty_iff_forall_notMem.1 ((h.f2 Φ).2 hnull)) w ⟨hw, hΦ⟩
    · intro x y hyx                                                                -- (F1) ⇒
      by_contra hcon
      push Not at hcon
      exact hyx ((h.f1 y x).1 fun w hw => ⟨hw.1, hcon w hw.1 hw.2⟩)
  · rintro ⟨hF, hS⟩
    have F1 : ∀ Φ Ψ, t W Φ ⊆ t W Ψ ↔ Imp R Φ Ψ := by
      intro Φ Ψ
      refine ⟨fun h => ?_, fun h w hw => ⟨hw.1, (hF w hw.1).1.up Φ hw.2 Ψ h⟩⟩
      by_contra hn
      obtain ⟨g, hg, hΦ, hΨ⟩ := hS Ψ Φ hn
      exact hΨ (h ⟨hg, hΦ⟩).2
    refine ⟨fun w hw => (hF w hw).1.nonempty, F1, fun Φ => ⟨fun h Ψ => ?_, fun hnull => ?_⟩,
      fun Φ Ψ w hw => ?_⟩
    · exact (F1 Φ Ψ).1 (h ▸ empty_subset _)
    · exact eq_empty_of_forall_notMem fun w hw => (hF w hw.1).2 Φ hw.2 hnull
    · obtain ⟨Γ, hΓ, h₁, h₂⟩ := (hF w hw.1.1).1.directed Φ hw.1.2 Ψ hw.2.2
      exact ⟨Γ, ⟨hw.1.1, hΓ⟩, h₁, h₂⟩

/-- The irreducible filters form an interpretation (they strongly separate points). -/
theorem isInterp_irred : IsInterp R {f | IsIrred (Imp R) f} :=
  (isInterp_iff R).2 ⟨fun _ hf => hf.1, (sepoints_irred (r := Imp R)).separates⟩

/-- **Theorem 1 (`thm:iounoprob`).**  If `R` is reflexive and transitive, an interpretation
exists. -/
theorem iounoprob : ∃ W, IsInterp R W := ⟨_, isInterp_irred R⟩

/-- **Definition 4** (set-consistency). -/
def SetConsistent (W : Set (Set (K L))) : Prop := ∀ Φ Ψ, t W (Φ ⊔ Ψ) = t W Φ ∪ t W Ψ

/-- **Definition 5** (articulate). -/
def Articulate : Prop :=
  ∀ Φ Ψ Γ : K L, Imp R Γ (Φ ⊔ Ψ) →
    Imp R Γ Φ ∨ Imp R Γ Ψ ∨
      ∃ Φ' Ψ', Imp R Φ' Φ ∧ Imp R Ψ' Ψ ∧ Imp R Γ (Φ' ⊔ Ψ') ∧ Imp R (Φ' ⊔ Ψ') Γ

/-- The tex's `Articulate` is the abstract `Artic` for the preorder `Imp`. -/
theorem articulate_artic (hA : Articulate R) : Artic (Imp R) := by
  refine ⟨fun Φ Ψ => ⟨_, isJoin_sup R Φ Ψ⟩, fun Φ Ψ j Γ hj hΓ => ?_⟩
  have h₁ : Imp R j (Φ ⊔ Ψ) := (hj _).1 ⟨imp_of_le R le_sup_left, imp_of_le R le_sup_right⟩
  rcases hA Φ Ψ Γ (trans_of (Imp R) hΓ h₁) with h | h | ⟨Φ', Ψ', h₁, h₂, h₃, h₄⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨Φ', Ψ', h₁, h₂, fun z => ?_⟩)
    rw [imp_sup R]
    exact ⟨fun h => trans_of (Imp R) h₃ h, fun h => trans_of (Imp R) h₄ h⟩

/-- **Corollary 2 (`cor:art`).** -/
theorem art_iff_setConsistent :
    (Articulate R → ∃ W, IsInterp R W ∧ SetConsistent W) ∧
    (FinGen (Imp R) → (∃ W, IsInterp R W ∧ SetConsistent W) → Articulate R) := by
  constructor
  · -- sufficiency: the prime filters are a set-consistent interpretation
    intro hA
    have hArt := articulate_artic R hA
    have hI : IsInterp R {f | IsPrime (Imp R) f} :=
      (isInterp_iff R).2 ⟨fun _ hf => hf.1, (sepoints_prime hArt).separates⟩
    refine ⟨_, hI, fun Φ Ψ => Subset.antisymm (fun w ⟨hw, hΦΨ⟩ => ?_) ?_⟩
    · rcases hw.2 Φ Ψ _ (isJoin_sup R Φ Ψ) hΦΨ with h | h
      exacts [Or.inl ⟨hw, h⟩, Or.inr ⟨hw, h⟩]
    · exact union_subset ((hI.f1 _ _).2 (imp_of_le R le_sup_left))
        ((hI.f1 _ _).2 (imp_of_le R le_sup_right))
  · -- necessity
    intro hfin ⟨W, hW, hsc⟩ Φ Ψ Γ hΓ
    have hΓ' : t W Γ ⊆ t W Φ ∪ t W Ψ := hsc Φ Ψ ▸ (hW.f1 _ _).2 hΓ
    -- `Φ' := ⋃ Φ_w` over `w ∈ t(Γ) ∩ t(Φ)`; finiteness of the classes makes this a finite union
    have key : ∀ Φ : K L, (t W Γ ∩ t W Φ).Nonempty →
        ∃ Φ', Imp R Φ' Γ ∧ Imp R Φ' Φ ∧ t W Γ ∩ t W Φ ⊆ t W Φ' := by
      intro Φ ⟨w₀, hw₀⟩
      set S : Set (K L) := {Θ | Imp R Θ Γ ∧ Imp R Θ Φ} with hSdef
      -- every `w ∈ t(Γ) ∩ t(Φ)` lies in some `t(Φ_w)` with `Φ_w ∈ S`
      have hS : ∀ w ∈ t W Γ ∩ t W Φ, ∃ Θ ∈ S, w ∈ t W Θ := fun w hw => by
        obtain ⟨Θ, hΘ, h₁, h₂⟩ := hW.f3 Γ Φ w hw
        exact ⟨Θ, ⟨h₁, h₂⟩, hΘ⟩
      obtain ⟨Θ₀, hΘ₀, -⟩ := hS w₀ hw₀
      have hrange : (range (t W)).Finite := hfin.finite_range fun x y h h' =>
        Subset.antisymm ((hW.f1 _ _).2 h) ((hW.f1 _ _).2 h')
      obtain ⟨s, hsS, hsfin, himg⟩ := Set.exists_subset_image_finite_and
        (p := fun u => u = t W '' S).1 ⟨t W '' S, Subset.rfl, hrange.subset (image_subset_range _ _), rfl⟩
      -- `S` is closed under `⊔`, so a finite union of its members lies in `S`
      have build : ∀ u : Set (K L), u.Finite → u ⊆ S →
          ∃ Φ' ∈ S, ⋃ θ ∈ u, t W θ ⊆ t W Φ' := by
        intro u hu
        induction u, hu using Set.Finite.induction_on with
        | empty => exact fun _ => ⟨Θ₀, hΘ₀, by simp⟩
        | @insert a u _ _ ih =>
          intro hsub
          obtain ⟨Φ', hΦ', hsubΦ'⟩ := ih ((subset_insert _ _).trans hsub)
          have ha' : a ∈ S := hsub (mem_insert _ _)
          refine ⟨Φ' ⊔ a, ⟨(imp_sup R).1 ⟨hΦ'.1, ha'.1⟩, (imp_sup R).1 ⟨hΦ'.2, ha'.2⟩⟩, ?_⟩
          refine iUnion₂_subset fun θ hθ => ?_
          rcases hθ with rfl | hθ
          · exact (hW.f1 _ _).2 (imp_of_le R le_sup_right)
          · exact (subset_iUnion₂ θ hθ).trans (hsubΦ'.trans ((hW.f1 _ _).2 (imp_of_le R le_sup_left)))
      obtain ⟨Φ', hΦ', hsub⟩ := build s hsfin hsS
      refine ⟨Φ', hΦ'.1, hΦ'.2, fun w hw => ?_⟩
      obtain ⟨Θ, hΘ, hwΘ⟩ := hS w hw
      obtain ⟨θ, hθ, hθΘ⟩ : t W Θ ∈ t W '' s := himg ▸ ⟨Θ, hΘ, rfl⟩
      exact hsub (mem_iUnion₂.2 ⟨θ, hθ, hθΘ ▸ hwΘ⟩)
    by_cases h₁ : (t W Γ ∩ t W Φ).Nonempty
    · by_cases h₂ : (t W Γ ∩ t W Ψ).Nonempty
      · obtain ⟨Φ', a₁, a₂, ha⟩ := key Φ h₁
        obtain ⟨Ψ', b₁, b₂, hb⟩ := key Ψ h₂
        refine Or.inr (Or.inr ⟨Φ', Ψ', a₂, b₂, ?_, (imp_sup R).1 ⟨a₁, b₁⟩⟩)
        refine (hW.f1 _ _).1 fun w hw => ?_
        rcases hΓ' hw with h | h
        · exact (hW.f1 _ _).2 (imp_of_le R le_sup_left) (ha ⟨hw, h⟩)
        · exact (hW.f1 _ _).2 (imp_of_le R le_sup_right) (hb ⟨hw, h⟩)
      · exact Or.inl ((hW.f1 _ _).1 fun w hw =>
          (hΓ' hw).resolve_right fun h => h₂ ⟨w, hw, h⟩)
    · exact Or.inr (Or.inl ((hW.f1 _ _).1 fun w hw =>
        (hΓ' hw).resolve_left fun h => h₁ ⟨w, hw, h⟩))

/-! ### Identification: Theorem 3 (`thm:maxstatespace`) -/

/-- **Definition 6**: `W` is *maximal*, i.e. extends every interpretation. -/
def IsMax (W : Set (Set (K L))) : Prop := IsInterp R W ∧ ∀ W', IsInterp R W' → W' ⊆ W

/-- **Definition 6**: `W` is *minimal*, i.e. is extended by every interpretation. -/
def IsMin (W : Set (Set (K L))) : Prop := IsInterp R W ∧ ∀ W', IsInterp R W' → W ⊆ W'

/-- **Definition 6**: property (i) of canonicity: every state of every interpretation is an intersection of
states of `W`. -/
def Generates (W : Set (Set (K L))) : Prop :=
  ∀ W', IsInterp R W' → ∀ w' ∈ W', ∃ E ⊆ W, w' = ⋂₀ E

/-- **Definition 6**: `W` is *canonical*: (i) holds, and (ii) every interpretation with (i) extends `W`. -/
def IsCanonical (W : Set (Set (K L))) : Prop :=
  IsInterp R W ∧ Generates R W ∧ ∀ W', IsInterp R W' → Generates R W' → W ⊆ W'

/-- The proper filters form a maximal interpretation. -/
theorem isMax_pfilter : IsMax R {f | IsPFilter (Imp R) f} :=
  ⟨(isInterp_iff R).2 ⟨fun _ hf => hf, fun x y h =>
      let ⟨g, hg, h'⟩ := ((isInterp_iff R).1 (isInterp_irred R)).2 x y h
      ⟨g, hg.1, h'⟩⟩,
   fun _ hW' _ hw => ((isInterp_iff R).1 hW').1 _ hw⟩

/-- **Theorem 3 (`thm:maxstatespace`), part 1.**  The proper filters form the unique maximal
interpretation. -/
theorem maxstatespace_1 : ∃! W, IsMax R W :=
  ⟨_, isMax_pfilter R, fun W hW => Subset.antisymm (isMax_pfilter R |>.2 W hW.1) (hW.2 _ (isMax_pfilter R).1)⟩

/-- Core of part 2: if `R` is finitely generated, every irreducible filter is a state of every
interpretation. -/
theorem irred_mem [IsPreorder (K L) R] (hfin : FinGen (Imp R)) {W : Set (Set (K L))}
    (hW : IsInterp R W) {f : Set (K L)} (hf : IsIrred (Imp R) f) : f ∈ W := by
  obtain ⟨Φ, hΦ, hfΦ⟩ := hf.1.principal hfin           -- all filters are principal
  have hFW := ((isInterp_iff R).1 hW).1
  have hne : (t W Φ).Nonempty := nonempty_iff_ne_empty.2 fun h => hf.1.2 Φ hΦ ((hW.f2 Φ).1 h)
  have hGf : ⋂₀ t W Φ = f := by
    refine Subset.antisymm (fun Γ hΓ => ?_) fun Γ hΓ w hw => ?_
    · rw [hfΦ]
      exact (hW.f1 Φ Γ).1 fun w hw => ⟨hw.1, hΓ w hw⟩
    · rw [hfΦ] at hΓ
      exact (hFW w hw.1).1.up Φ hw.2 Γ hΓ
  exact (hf.2 _ hne (fun w hw => hFW w hw.1) hGf).1

/-- **Theorem 3 (`thm:maxstatespace`), part 2.**  If `R` is finitely generated, the irreducible
filters are the unique minimal interpretation. -/
theorem maxstatespace_2 (hfin : FinGen (Imp R)) : ∃! W, IsMin R W := by
  have hmin : IsMin R {f | IsIrred (Imp R) f} :=
    ⟨isInterp_irred R, fun _ hW' _ hf => irred_mem R hfin hW' hf⟩
  exact ⟨_, hmin, fun W hW => Subset.antisymm (hW.2 _ hmin.1) (hmin.2 W hW.1)⟩

/-- **Definition 9** (`def:canonical`), canonical interpretation: the irreducible filters other than the whole space. -/
def W₀ : Set (Set (K L)) := {f | IsIrred (Imp R) f ∧ f ≠ univ}

theorem W₀_canonical : IsCanonical R (W₀ R) := by
  have hsep : StrongSep (Imp R) (W₀ R) := fun f hf x hx => by
    obtain ⟨g, hg, h₁, h₂⟩ := sepoints_irred f hf x hx
    exact ⟨g, ⟨hg, fun h => h₂ (h ▸ mem_univ x)⟩, h₁, h₂⟩
  have hI : IsInterp R (W₀ R) := (isInterp_iff R).2 ⟨fun _ hf => hf.1.1, hsep.separates⟩
  refine ⟨hI, fun W' hW' w hw => ?_, ?_⟩
  · -- (i): `w` is the intersection of the states of `W₀` above it
    have hwf := ((isInterp_iff R).1 hW').1 w hw
    refine ⟨{g ∈ W₀ R | w ⊆ g}, fun g hg => hg.1, Subset.antisymm (fun Λ hΛ g hg => hg.2 hΛ) ?_⟩
    intro Λ hΛ
    by_contra hΛw
    obtain ⟨g, hg, h₁, h₂⟩ := hsep w hwf Λ hΛw
    exact h₂ (hΛ g ⟨hg, h₁⟩)
  · -- (ii): irreducibility forces `g ∈ E ⊆ W'`
    rintro W' hW' hgen g ⟨hg, hgu⟩
    obtain ⟨E, hEW, hE⟩ := hgen _ hI g ⟨hg, hgu⟩
    have hE' : E.Nonempty := nonempty_iff_ne_empty.2 fun h => hgu (by rw [hE, h, sInter_empty])
    exact hEW (hg.2 E hE' (fun e he => ((isInterp_iff R).1 hW').1 e (hEW he)) hE.symm)

/-- **Theorem 3 (`thm:maxstatespace`), part 3** (existence and uniqueness of the canonical
interpretation). -/
theorem maxstatespace_3 : ∃! W, IsCanonical R W :=
  ⟨_, W₀_canonical R, fun W hW => Subset.antisymm
    (hW.2.2 _ (W₀_canonical R).1 (W₀_canonical R).2.1) ((W₀_canonical R).2.2 W hW.1 hW.2.1)⟩

/-- **Theorem 3 (`thm:maxstatespace`), part 3** (coincidence with the minimal interpretation when
`R` is finitely generated). -/
theorem maxstatespace_3' (hfin : FinGen (Imp R)) (W : Set (Set (K L))) :
    IsCanonical R W ↔ IsMin R W := by
  have hmin : IsMin R (W₀ R) :=
    ⟨(W₀_canonical R).1, fun _ hW' _ hf => irred_mem R hfin hW' hf.1⟩
  have c₁ : IsCanonical R W ↔ W = W₀ R :=
    ⟨fun h => (maxstatespace_3 R).unique h (W₀_canonical R), fun h => h ▸ W₀_canonical R⟩
  have c₂ : IsMin R W ↔ W = W₀ R :=
    ⟨fun h => (maxstatespace_2 R hfin).unique h hmin, fun h => h ▸ hmin⟩
  rw [c₁, c₂]

/-- **Theorem 3 (`thm:maxstatespace`), part 4.** -/
theorem maxstatespace_4 {W Wm Wp : Set (Set (K L))} (hm : IsInterp R Wm) (hp : IsInterp R Wp)
    (h₁ : Wm ⊆ W) (h₂ : W ⊆ Wp) : IsInterp R W :=
  (isInterp_iff R).2 ⟨fun w hw => ((isInterp_iff R).1 hp).1 w (h₂ hw), fun x y h =>
    let ⟨g, hg, h'⟩ := ((isInterp_iff R).1 hm).2 x y h
    ⟨g, h₁ hg, h'⟩⟩


/-! ### Structured languages: Theorem 4 (`thm:rep-art`) -/

section Structured

variable [Min L] [Max L] [Compl L]   -- `∧ ↔ ⊓`, `∨ ↔ ⊔`, `¬ ↔ ᶜ`

/-- The singleton contingency `{φ}` of a statement. -/
def stmt (φ : L) : K L := ⟨{φ}, singleton_nonempty φ⟩

/-- Axiom (C): understanding conjunction. -/
def AxC : Prop := ∀ (φ ψ : L) Γ, Imp R Γ (stmt φ) ∧ Imp R Γ (stmt ψ) ↔ Imp R Γ (stmt (φ ⊓ ψ))

/-- Axiom (D): understanding disjunction. -/
def AxD : Prop := ∀ (φ ψ : L) Γ, Imp R (stmt φ) Γ ∧ Imp R (stmt ψ) Γ ↔ Imp R (stmt (φ ⊔ ψ)) Γ

/-- Axiom (N): understanding negation. -/
def AxN : Prop := ∀ (φ : L) Γ, Disj (Imp R) (stmt φ) (stmt φᶜ) ∧ Imp R Γ (stmt φ ⊔ stmt φᶜ)

variable {R}

/-- Semantic counterparts of the axioms (valid in a *single* interpretation `W`). -/
def PC (W : Set (Set (K L))) : Prop :=
  ∀ φ ψ : L, t W (stmt (φ ⊓ ψ)) = t W (stmt φ) ∩ t W (stmt ψ)
def PD (W : Set (Set (K L))) : Prop :=
  ∀ φ ψ : L, t W (stmt (φ ⊔ ψ)) = t W (stmt φ ⊔ stmt ψ)
def PN (W : Set (Set (K L))) : Prop :=
  ∀ φ : L, t W (stmt φ) ∩ t W (stmt φᶜ) = ∅ ∧ t W (stmt φ ⊔ stmt φᶜ) = W

section WithW
variable {W : Set (Set (K L))}

/-- For one (hence every) interpretation, (C) is equivalent to `t(φ ∧ ψ) = t(φ) ∩ t(ψ)`. -/
theorem axC_iff (hW : IsInterp R W) : AxC R ↔ PC W := by
  constructor
  · intro h φ ψ
    have h₁ := (h φ ψ (stmt (φ ⊓ ψ))).2 (refl_of (Imp R) _)
    refine Subset.antisymm (subset_inter ((hW.f1 _ _).2 h₁.1) ((hW.f1 _ _).2 h₁.2)) fun w hw => ?_
    obtain ⟨Γ, hΓ, h₂, h₃⟩ := hW.f3 _ _ w hw
    exact (hW.f1 _ _).2 ((h φ ψ Γ).1 ⟨h₂, h₃⟩) hΓ
  · intro h φ ψ Γ
    simp only [← hW.f1, h φ ψ, subset_inter_iff]

/-- (D) says exactly that `φ ∨ ψ` and `{φ, ψ}` are equivalent contingencies. -/
theorem axD_iff_equiv : AxD R ↔ ∀ φ ψ : L, Imp R (stmt (φ ⊔ ψ)) (stmt φ ⊔ stmt ψ) ∧
    Imp R (stmt φ ⊔ stmt ψ) (stmt (φ ⊔ ψ)) := by
  constructor
  · intro h φ ψ
    exact ⟨(h φ ψ _).1 ⟨imp_of_le R le_sup_left, imp_of_le R le_sup_right⟩,
      (imp_sup R).1 ((h φ ψ _).2 (refl_of (Imp R) _))⟩
  · intro h φ ψ Γ
    rw [imp_sup R]
    exact ⟨fun h' => trans_of (Imp R) (h φ ψ).1 h', fun h' => trans_of (Imp R) (h φ ψ).2 h'⟩

theorem axD_iff (hW : IsInterp R W) : AxD R ↔ PD W := by
  rw [axD_iff_equiv]
  refine forall_congr' fun φ => forall_congr' fun ψ => ?_
  rw [Set.Subset.antisymm_iff, hW.f1, hW.f1]

theorem axN_iff (hW : IsInterp R W) : AxN R ↔ PN W := by
  have hF := ((isInterp_iff R).1 hW).1
  constructor
  · intro h φ
    refine ⟨eq_empty_of_forall_notMem fun w hw => ?_, Subset.antisymm (fun w hw => hw.1) fun w hw => ?_⟩
    · obtain ⟨Γ, hΓ, h₁, h₂⟩ := hW.f3 _ _ w hw
      exact eq_empty_iff_forall_notMem.1 ((hW.f2 Γ).2 ((h φ Γ).1 Γ h₁ h₂)) w hΓ
    · obtain ⟨Γ, hΓ⟩ := (hF w hw).1.nonempty
      exact ⟨hw, (hF w hw).1.up Γ hΓ _ ((h φ Γ).2)⟩
  · intro h φ Γ
    refine ⟨fun Γ' h₁ h₂ => (hW.f2 Γ').1 (subset_empty_iff.1
      ((subset_inter ((hW.f1 _ _).2 h₁) ((hW.f1 _ _).2 h₂)).trans (h φ).1.le)), ?_⟩
    refine (hW.f1 _ _).1 fun w hw => ?_
    rw [(h φ).2]
    exact hw.1

end WithW

/-- **Theorem 4 (`thm:rep-art`) (1).** -/
theorem rep_art_C : AxC R ↔ ∀ W, IsInterp R W → PC W :=
  ⟨fun h _ hW => (axC_iff hW).1 h, fun h => let ⟨W, hW⟩ := iounoprob R; (axC_iff hW).2 (h W hW)⟩

/-- **Theorem 4 (`thm:rep-art`) (2).** -/
theorem rep_art_D (hA : Articulate R) : AxD R ↔ ∀ W, IsInterp R W → SetConsistent W →
    ∀ φ ψ : L, t W (stmt (φ ⊔ ψ)) = t W (stmt φ) ∪ t W (stmt ψ) := by
  constructor
  · intro h W hW hsc φ ψ
    rw [(axD_iff hW).1 h φ ψ, hsc]
  · intro h
    obtain ⟨W, hW, hsc⟩ := (art_iff_setConsistent R).1 hA
    exact (axD_iff hW).2 fun φ ψ => by rw [h W hW hsc φ ψ, hsc]

/-- **Theorem 4 (`thm:rep-art`) (3).** -/
theorem rep_art_N (hA : Articulate R) : AxN R ↔ ∀ W, IsInterp R W → SetConsistent W →
    ∀ φ : L, t W (stmt φᶜ) = W \ t W (stmt φ) := by
  constructor
  · intro h W hW hsc φ
    obtain ⟨h₁, h₂⟩ := (axN_iff hW).1 h φ
    rw [hsc] at h₂
    ext w
    refine ⟨fun hw => ⟨hw.1, fun hw' => ?_⟩, fun ⟨hwW, hw'⟩ => ?_⟩
    · exact eq_empty_iff_forall_notMem.1 h₁ w ⟨hw', hw⟩
    · have : w ∈ t W (stmt φ) ∪ t W (stmt φᶜ) := by rw [h₂]; exact hwW
      exact this.resolve_left hw'
  · intro h
    obtain ⟨W, hW, hsc⟩ := (art_iff_setConsistent R).1 hA
    refine (axN_iff hW).2 fun φ => ⟨?_, ?_⟩
    · rw [h W hW hsc φ]; exact inter_sdiff_self _ _
    · rw [hsc, h W hW hsc φ]; exact union_sdiff_cancel fun w hw => hw.1

end Structured

/-! ### Dynamic preferences: Theorem 5 (`thm:standardUpdating`) and corollaries -/

section Updating

-- the posterior preference `R°`
variable (R' : K L → K L → Prop) [IsPreorder (K L) R']

/-- **Definition 8**: `(R, R°)` is *event-based*: `R°` is interpreted by a subset of an interpretation of `R`. -/
def EventBased : Prop := ∃ W W', IsInterp R W ∧ IsInterp R' W' ∧ W' ⊆ W

/-- (DC-A) Preservation of implication. -/
def DCA : Prop := ∀ Ψ Λ, Imp R Ψ Λ → Imp R' Ψ Λ

/-- (DC-B) Foresight. -/
def DCB : Prop := ∀ Ψ Γ Λ, Imp R' Ψ Γ → ¬ Imp R' Ψ Λ → ∃ Φ, Imp R Φ Ψ ∧ Imp R Φ Γ ∧ ¬ Imp R' Φ Λ

/-- (BS) Bi-separation. -/
def BS : Prop :=
  ∀ Ψ Λ, ¬ Imp R' Ψ Λ → ∃ f, IsPFilter (Imp R) f ∧ IsPFilter (Imp R') f ∧ Ψ ∈ f ∧ Λ ∉ f

/-- **Lemma 13 (`lem:BS`).** -/
theorem eventBased_iff_BS : EventBased R R' ↔ BS R R' := by
  constructor
  · rintro ⟨W, W', hW, hW', hsub⟩ Ψ Λ h
    have : ¬ t W' Ψ ⊆ t W' Λ := fun hh => h ((hW'.f1 _ _).1 hh)
    obtain ⟨w, hwΨ, hwΛ⟩ := not_subset.1 this
    exact ⟨w, ((isInterp_iff R).1 hW).1 w (hsub hwΨ.1), ((isInterp_iff R').1 hW').1 w hwΨ.1,
      hwΨ.2, fun hΛ => hwΛ ⟨hwΨ.1, hΛ⟩⟩
  · intro hBS
    refine ⟨_, {f | IsPFilter (Imp R) f ∧ IsPFilter (Imp R') f}, (isMax_pfilter R).1,
      (isInterp_iff R').2 ⟨fun f hf => hf.2, fun x y h => ?_⟩, fun f hf => hf.1⟩
    obtain ⟨f, h₁, h₂, hy, hx⟩ := hBS y x h
    exact ⟨f, ⟨h₁, h₂⟩, hy, hx⟩

theorem bs_dca (hBS : BS R R') : DCA R R' := fun Ψ Λ h => by
  by_contra h'
  obtain ⟨f, hf, -, hΨ, hΛ⟩ := hBS Ψ Λ h'
  exact hΛ (hf.1.up Ψ hΨ Λ h)

theorem bs_dcb (hBS : BS R R') : DCB R R' := fun Ψ Γ Λ h₁ h₂ => by
  obtain ⟨f, hf, hf', hΨ, hΛ⟩ := hBS Ψ Λ h₂
  obtain ⟨Φ, hΦ, a, b⟩ := hf.1.directed Ψ hΨ Γ (hf'.1.up Ψ hΨ Γ h₁)
  exact ⟨Φ, a, b, fun h => hΛ (hf'.1.up Φ hΦ Λ h)⟩

/-- Converse direction of the theorem (finitely generated case): take an `R°`-*minimal* element
`Ψ` of `{Ψ | Ψ ⇒° Δ, Ψ ⇏° Λ}`; the filter is `↑°Ψ`. -/
theorem bs_of_dc (hfin : FinGen (Imp R)) (hA : DCA R R') (hB : DCB R R') : BS R R' := by
  intro Δ Λ hΔΛ
  obtain ⟨Ψ, ⟨hΨΔ, hΨΛ⟩, hmin⟩ := exists_min (r := Imp R) (r' := Imp R') hfin
    (fun x y h _ => hA x y h) (A := {Ψ | Imp R' Ψ Δ ∧ ¬ Imp R' Ψ Λ})
    ⟨Δ, refl_of (Imp R') Δ, hΔΛ⟩
  have hF' : IsPFilter (Imp R') {Θ | Imp R' Ψ Θ} :=
    ⟨⟨⟨Ψ, refl_of (Imp R') Ψ⟩, fun _ h _ h' => trans_of (Imp R') h h',
      fun a ha b hb => ⟨Ψ, refl_of (Imp R') Ψ, ha, hb⟩⟩,
     fun Θ hΘ hnull => hΨΛ (trans_of (Imp R') hΘ (hnull Λ))⟩
  refine ⟨_, ⟨⟨⟨Ψ, refl_of (Imp R') Ψ⟩, fun Θ hΘ Θ' h => trans_of (Imp R') hΘ (hA Θ Θ' h), ?_⟩,
    fun Θ hΘ hnull => hF'.2 Θ hΘ fun y => hA _ _ (hnull y)⟩, hF', hΨΔ, hΨΛ⟩
  intro Γ hΓ Γ' hΓ'
  obtain ⟨Φ, h₁, h₂, h₃⟩ := hB Ψ Γ Λ hΓ hΨΛ
  obtain ⟨Φ', h₄, h₅, h₆⟩ := hB Φ Γ' Λ (trans_of (Imp R') (hA _ _ h₁) hΓ') h₃
  have h₇ : Imp R' Φ' Ψ := hA _ _ (trans_of (Imp R) h₄ h₁)
  exact ⟨Φ', hmin Φ' ⟨trans_of (Imp R') h₇ hΨΔ, h₆⟩ h₇, trans_of (Imp R) h₄ h₂, h₅⟩

/-- **Theorem 5 (`thm:standardUpdating`).** -/
theorem standardUpdating :
    (EventBased R R' → DCA R R' ∧ DCB R R') ∧
    (FinGen (Imp R) → DCA R R' → DCB R R' → EventBased R R') :=
  ⟨fun h => ⟨bs_dca R R' ((eventBased_iff_BS R R').1 h), bs_dcb R R' ((eventBased_iff_BS R R').1 h)⟩,
   fun hfin hA hB => (eventBased_iff_BS R R').2 (bs_of_dc R R' hfin hA hB)⟩

/-- **Corollary 7 (`thm:qStandad`).** -/
theorem implication_based : DCA R R' ↔ ∃ (W W' : Set (Set (K L))) (h : Set (Set (K L)) → Set (Set (K L))),
    IsInterp R W ∧ IsInterp R' W' ∧ Monotone h ∧ ∀ Φ, t W' Φ = h (t W Φ) := by
  constructor
  · intro hA
    obtain ⟨W, hW⟩ := iounoprob R
    obtain ⟨W', hW'⟩ := iounoprob R'
    -- `h(A)` collects the new truth sets of all `Ψ` whose old truth set lies in `A`
    refine ⟨W, W', fun A => ⋃ Ψ ∈ {Ψ | t W Ψ ⊆ A}, t W' Ψ, hW, hW', fun A B hAB => ?_, fun Φ => ?_⟩
    · exact biUnion_subset_biUnion_left fun Ψ (hΨ : t W Ψ ⊆ A) => (hΨ.trans hAB : t W Ψ ⊆ B)
    · refine Subset.antisymm (subset_biUnion_of_mem (u := fun Ψ => t W' Ψ) (x := Φ)
        (show t W Φ ⊆ t W Φ from subset_rfl)) (iUnion₂_subset fun Ψ hΨ => ?_)
      exact (hW'.f1 _ _).2 (hA _ _ ((hW.f1 _ _).1 hΨ))
  · rintro ⟨W, W', h, hW, hW', hmono, heq⟩ Ψ Λ hΨΛ
    refine (hW'.f1 _ _).1 ?_
    rw [heq, heq]
    exact hmono ((hW.f1 _ _).2 hΨΛ)

/-- **Corollary 6 (`cor:persistence`).**  Event-based updating preserves (C), (D), (N). -/
theorem persistence [Min L] [Max L] [Compl L] (h : EventBased R R') :
    (AxC R → AxC R') ∧ (AxD R → AxD R') ∧ (AxN R → AxN R') := by
  obtain ⟨W, W', hW, hW', hsub⟩ := h
  have ht : ∀ Φ : K L, t W' Φ = t W Φ ∩ W' := fun Φ => by
    ext w; exact ⟨fun ⟨a, b⟩ => ⟨⟨hsub a, b⟩, a⟩, fun ⟨⟨_, b⟩, a⟩ => ⟨a, b⟩⟩
  refine ⟨fun hC => (axC_iff hW').2 fun φ ψ => ?_, fun hD => (axD_iff hW').2 fun φ ψ => ?_,
    fun hN => (axN_iff hW').2 fun φ => ?_⟩
  · simp only [ht, (axC_iff hW).1 hC φ ψ]
    exact inter_inter_distrib_right _ _ _
  · simp only [ht, (axD_iff hW).1 hD φ ψ]
  · obtain ⟨n₁, n₂⟩ := (axN_iff hW).1 hN φ
    refine ⟨?_, ?_⟩
    · rw [ht, ht, ← inter_inter_distrib_right, n₁, empty_inter]
    · rw [ht, n₂]; exact inter_eq_right.2 hsub

end Updating

end Implication

end FCT
