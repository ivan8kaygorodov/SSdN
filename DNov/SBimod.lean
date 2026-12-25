import DNov.BimodW4

/-!
# §6.3: Proposition `prop:sbimod` (superbimodules over an algebra with zero odd part)

`𝓜 = 𝓜₀ ⊕ 𝓜₁`, `ℓ, r` preserve `𝓜₀, 𝓜₁`; the split null extension `𝔄 ⊕ 𝓜` is graded by
`(𝔄 ⊕ 𝓜₀, 𝓜₁)`.
* (A) `sbimod_iff`: it is a `δ`-Novikov superalgebra iff `𝓜` is a bimodule;
* (B) `sbimod_irred`: an irreducible superbimodule is an irreducible bimodule concentrated in
  `𝓜₀` or in `𝓜₁`;
* (C) `sbimod_sum`: direct sum decompositions of `𝓜₀` and `𝓜₁` into irreducible bimodules give a
  decomposition of `𝓜` into irreducible superbimodules.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K A M : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup M] [Module K M]
  {μ : Mult K A} {ℓ r : A →ₗ[K] End K M} {M0 M1 : Submodule K M}

/-- the grading `(𝔄 ⊕ 𝓜₀, 𝓜₁)` of the split null extension -/
def sGrading (μ : Mult K A) (ℓ r : A →ₗ[K] End K M) (M0 M1 : Submodule K M) (hc : IsCompl M0 M1)
    (hp : ∀ x, ∀ i : ZMod 2, ∀ u ∈ (if i = 0 then M0 else M1),
      ℓ x u ∈ (if i = 0 then M0 else M1) ∧ r x u ∈ (if i = 0 then M0 else M1)) :
    Grading (splitExt μ ℓ r) where
  part i := if i = 0 then (⊤ : Submodule K A).prod M0 else (⊥ : Submodule K A).prod M1
  compl := by
    simp only [if_true, one_ne_zero, if_false]
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro ⟨a, u⟩ ⟨⟨-, h0⟩, ⟨ha, h1⟩⟩
      simp only [Submodule.mem_bot] at ha ⊢
      have : u ∈ M0 ⊓ M1 := ⟨h0, h1⟩
      rw [hc.inf_eq_bot, Submodule.mem_bot] at this
      exact Prod.ext ha this
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨a, u⟩ -
      obtain ⟨u0, h0, u1, h1, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top : u ∈ M0 ⊔ M1)
      have : ((a, u0 + u1) : A × M) = (a, u0) + (0, u1) := by simp
      rw [this]
      exact Submodule.add_mem_sup ⟨trivial, h0⟩ ⟨Submodule.zero_mem _, h1⟩
  mul_mem := by
    intro i j x y hx hy
    obtain ⟨a, u⟩ := x; obtain ⟨b, v⟩ := y
    rcases Grading.part_cases i with rfl | rfl <;> rcases Grading.part_cases j with rfl | rfl
    · simp only [if_true, Submodule.mem_prod] at hx hy ⊢
      exact ⟨trivial, M0.add_mem ((hp a 0 v (by simpa using hy.2)).1)
        ((hp b 0 u (by simpa using hx.2)).2)⟩
    · simp only [if_true, one_ne_zero, if_false, Submodule.mem_prod, Submodule.mem_bot, zero_add]
        at hx hy ⊢
      refine ⟨by simp [hy.1], ?_⟩
      simp only [splitExt_apply, hy.1, map_zero, LinearMap.zero_apply, add_zero]
      simpa using (hp a 1 v (by simpa using hy.2)).1
    · simp only [if_true, one_ne_zero, if_false, Submodule.mem_prod, Submodule.mem_bot, add_zero]
        at hx hy ⊢
      refine ⟨by simp [hx.1], ?_⟩
      simp only [splitExt_apply, hx.1, map_zero, LinearMap.zero_apply, zero_add]
      simpa using (hp b 1 u (by simpa using hx.2)).2
    · simp only [one_ne_zero, if_false, Submodule.mem_prod, Submodule.mem_bot,
        show (1 + 1 : ZMod 2) = 0 by decide, if_true] at hx hy ⊢
      simp [hx.1, hy.1]

section
variable (hc : IsCompl M0 M1)
  (hp : ∀ x, ∀ i : ZMod 2, ∀ u ∈ (if i = 0 then M0 else M1),
      ℓ x u ∈ (if i = 0 then M0 else M1) ∧ r x u ∈ (if i = 0 then M0 else M1))

lemma sG_odd {x : A × M} (hx : x ∈ (sGrading μ ℓ r M0 M1 hc hp).part 1) : x = (0, x.2) := by
  simp only [sGrading, one_ne_zero, if_false, Submodule.mem_prod, Submodule.mem_bot] at hx
  exact Prod.ext hx.1 rfl

/-- **Proposition `prop:sbimod` (A)**: the split null extension is a `δ`-Novikov superalgebra iff
`𝓜` is a bimodule -/
theorem sbimod_iff (δ : K) : IsDNovSuper δ (sGrading μ ℓ r M0 M1 hc hp) ↔ IsBimod δ μ ℓ r := by
  set G := sGrading μ ℓ r M0 M1 hc hp
  -- both identities hold trivially when two of the arguments are odd
  have t1 : ∀ u v : M, ∀ z : A × M, δ • splitExt μ ℓ r (splitExt μ ℓ r (0, u) (0, v)) z -
      splitExt μ ℓ r (0, u) (splitExt μ ℓ r (0, v) z) = 0 ∧
      δ • splitExt μ ℓ r (splitExt μ ℓ r (0, v) (0, u)) z -
      splitExt μ ℓ r (0, v) (splitExt μ ℓ r (0, u) z) = 0 := by
    intro u v z; constructor <;> ext <;> simp
  have t2 : ∀ u v : M, ∀ x : A × M, splitExt μ ℓ r (splitExt μ ℓ r x (0, u)) (0, v) = 0 := by
    intro u v x; ext <;> simp
  constructor
  · intro hS
    have hom1 : ∀ i j k x y z, x ∈ G.part i → y ∈ G.part j → z ∈ G.part k →
        δ • splitExt μ ℓ r (splitExt μ ℓ r x y) z - splitExt μ ℓ r x (splitExt μ ℓ r y z) =
        δ • splitExt μ ℓ r (splitExt μ ℓ r y x) z - splitExt μ ℓ r y (splitExt μ ℓ r x z) := by
      intro i j k x y z hx hy hz
      by_cases hij : i = 1 ∧ j = 1
      · obtain ⟨rfl, rfl⟩ := hij
        rw [sG_odd hc hp hx, sG_odd hc hp hy, (t1 _ _ z).1, (t1 _ _ z).2]
      · have := hS.1 i j k x y z hx hy hz
        rwa [sgn, if_neg hij, one_smul] at this
    have hom2 : ∀ i j k x y z, x ∈ G.part i → y ∈ G.part j → z ∈ G.part k →
        splitExt μ ℓ r (splitExt μ ℓ r x y) z = splitExt μ ℓ r (splitExt μ ℓ r x z) y := by
      intro i j k x y z hx hy hz
      by_cases hjk : j = 1 ∧ k = 1
      · obtain ⟨rfl, rfl⟩ := hjk
        rw [sG_odd hc hp hy, sG_odd hc hp hz, t2, t2]
      · have := hS.2 i j k x y z hx hy hz
        rwa [sgn, if_neg hjk, one_smul] at this
    refine ⟨fun x y z => ?_, fun x y z => ?_⟩
    · induction x using G.induction with
      | hh i x hx =>
        induction y using G.induction with
        | hh j y hy =>
          induction z using G.induction with
          | hh k z hz => exact hom1 i j k x y z hx hy hz
          | hadd z z' h1 h2 => simp only [map_add, smul_add] at h1 h2 ⊢; rw [add_sub_add_comm, h1, h2]; abel
        | hadd y y' h1 h2 => simp only [map_add, LinearMap.add_apply, smul_add] at h1 h2 ⊢
                             linear_combination (norm := module) h1 + h2
      | hadd x x' h1 h2 => simp only [map_add, LinearMap.add_apply, smul_add] at h1 h2 ⊢
                           linear_combination (norm := module) h1 + h2
    · induction x using G.induction with
      | hh i x hx =>
        induction y using G.induction with
        | hh j y hy =>
          induction z using G.induction with
          | hh k z hz => exact hom2 i j k x y z hx hy hz
          | hadd z z' h1 h2 => simp only [map_add, LinearMap.add_apply] at h1 h2 ⊢; rw [h1, h2]
        | hadd y y' h1 h2 => simp only [map_add, LinearMap.add_apply] at h1 h2 ⊢; rw [h1, h2]
      | hadd x x' h1 h2 => simp only [map_add, LinearMap.add_apply] at h1 h2 ⊢; rw [h1, h2]
  · intro hB
    refine ⟨fun i j k x y z hx hy hz => ?_, fun i j k x y z hx hy hz => ?_⟩
    · by_cases hij : i = 1 ∧ j = 1
      · obtain ⟨rfl, rfl⟩ := hij
        rw [sG_odd hc hp hx, sG_odd hc hp hy, (t1 _ _ z).1, (t1 _ _ z).2, smul_zero]
      · rw [sgn, if_neg hij, one_smul]; exact hB.1 x y z
    · by_cases hjk : j = 1 ∧ k = 1
      · obtain ⟨rfl, rfl⟩ := hjk
        rw [sG_odd hc hp hy, sG_odd hc hp hz, t2, t2, smul_zero]
      · rw [sgn, if_neg hjk, one_smul]; exact hB.2 x y z

/-- graded sub-superbimodules -/
def IsGrSub (ℓ r : A →ₗ[K] End K M) (M0 M1 N : Submodule K M) : Prop :=
  N = N ⊓ M0 ⊔ N ⊓ M1 ∧ IsInv ℓ r N

lemma grSub_of_le0 {N : Submodule K M} (hN : N ≤ M0) (hi : IsInv ℓ r N) : IsGrSub ℓ r M0 M1 N :=
  ⟨le_antisymm (fun u hu => Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hu, hN hu⟩)) (sup_le inf_le_left inf_le_left), hi⟩
lemma grSub_of_le1 {N : Submodule K M} (hN : N ≤ M1) (hi : IsInv ℓ r N) : IsGrSub ℓ r M0 M1 N :=
  ⟨le_antisymm (fun u hu => Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨hu, hN hu⟩)) (sup_le inf_le_left inf_le_left), hi⟩

include hp in
lemma M0_inv : IsInv ℓ r M0 := fun x u hu => by simpa using hp x 0 u (by simpa using hu)
include hp in
lemma M1_inv : IsInv ℓ r M1 := fun x u hu => by simpa using hp x 1 u (by simpa using hu)

include hc hp in
/-- **Proposition `prop:sbimod` (B)**: an irreducible superbimodule is an irreducible bimodule
concentrated in the even or in the odd part -/
theorem sbimod_irred (hne : (⊤ : Submodule K M) ≠ ⊥)
    (hirr : ∀ N, IsGrSub ℓ r M0 M1 N → N = ⊥ ∨ N = ⊤) :
    (M0 = ⊤ ∨ M1 = ⊤) ∧ IsIrredBimod ℓ r := by
  have hconc : M0 = ⊤ ∨ M1 = ⊤ := by
    rcases hirr M0 (grSub_of_le0 le_rfl (M0_inv hp)) with h0 | h0
    · right; have := hc.sup_eq_top; rwa [h0, bot_sup_eq] at this
    · left; exact h0
  refine ⟨hconc, hne, fun N hN => hirr N ?_⟩
  rcases hconc with h | h
  · exact grSub_of_le0 (h ▸ le_top) hN
  · exact grSub_of_le1 (h ▸ le_top) hN

lemma sSupIndep_union {s0 s1 : Set (Submodule K M)} (h0 : sSupIndep s0) (h1 : sSupIndep s1)
    (hd : Disjoint (sSup s0) (sSup s1)) : sSupIndep (s0 ∪ s1) := by
  have key : ∀ {s t : Set (Submodule K M)}, sSupIndep s → Disjoint (sSup s) (sSup t) →
      ∀ a ∈ s, Disjoint a (sSup ((s ∪ t) \ {a})) := by
    intro s t hs hd a ha
    have hle : sSup ((s ∪ t) \ {a}) ≤ sSup (s \ {a}) ⊔ sSup t := by
      refine sSup_le fun b ⟨hb, hba⟩ => ?_
      rcases hb with hb | hb
      · exact le_sup_of_le_left (le_sSup ⟨hb, hba⟩)
      · exact le_sup_of_le_right (le_sSup hb)
    apply Disjoint.mono_right hle
    rw [disjoint_iff, eq_bot_iff]
    have hB : sSup (s \ {a}) ≤ sSup s := sSup_le_sSup Set.diff_subset
    have ha' : a ≤ sSup s := le_sSup ha
    calc a ⊓ (sSup (s \ {a}) ⊔ sSup t) = a ⊓ (sSup s ⊓ (sSup (s \ {a}) ⊔ sSup t)) := by
          rw [← inf_assoc, inf_eq_left.2 ha']
      _ = a ⊓ (sSup (s \ {a}) ⊔ sSup t ⊓ sSup s) := by
          rw [inf_comm (sSup s), sup_inf_assoc_of_le _ hB]
      _ = a ⊓ sSup (s \ {a}) := by rw [inf_comm (sSup t), disjoint_iff.1 hd, sup_bot_eq]
      _ ≤ ⊥ := (disjoint_iff.1 (hs ha)).le
  intro a ha
  rcases ha with ha | ha
  · exact key h0 hd a ha
  · have := key h1 hd.symm a ha; rwa [Set.union_comm] at this

include hc in
/-- **Proposition `prop:sbimod` (C)**: decompositions of `𝓜₀` and `𝓜₁` into irreducible
bimodules give a decomposition of `𝓜` into irreducible graded sub-superbimodules -/
theorem sbimod_sum {s0 s1 : Set (Submodule K M)}
    (i0 : sSupIndep s0) (t0 : sSup s0 = M0)
    (r0 : ∀ N ∈ s0, N ≠ ⊥ ∧ IsInv ℓ r N ∧ ∀ N' ≤ N, IsInv ℓ r N' → N' = ⊥ ∨ N' = N)
    (i1 : sSupIndep s1) (t1 : sSup s1 = M1)
    (r1 : ∀ N ∈ s1, N ≠ ⊥ ∧ IsInv ℓ r N ∧ ∀ N' ≤ N, IsInv ℓ r N' → N' = ⊥ ∨ N' = N) :
    ∃ s : Set (Submodule K M), sSupIndep s ∧ sSup s = ⊤ ∧ ∀ N ∈ s, N ≠ ⊥ ∧
      IsGrSub ℓ r M0 M1 N ∧ ∀ N' ≤ N, IsGrSub ℓ r M0 M1 N' → N' = ⊥ ∨ N' = N := by
  refine ⟨s0 ∪ s1, sSupIndep_union i0 i1 (by rw [t0, t1]; exact hc.disjoint), ?_, ?_⟩
  · rw [sSup_union, t0, t1, hc.sup_eq_top]
  · rintro N (hN | hN)
    · obtain ⟨hne, hi, hm⟩ := r0 N hN
      exact ⟨hne, grSub_of_le0 (t0 ▸ le_sSup hN) hi, fun N' hle hg => hm N' hle hg.2⟩
    · obtain ⟨hne, hi, hm⟩ := r1 N hN
      exact ⟨hne, grSub_of_le1 (t1 ▸ le_sSup hN) hi, fun N' hle hg => hm N' hle hg.2⟩

end

end DNov
