import DNov.SBimod

/-!
# §6: Theorem `thm:F`

* `resB`, `isBimod_res`: the restriction of a bimodule to an invariant subspace;
* `decomp_map`: decompositions of an invariant subspace (as a bimodule) give decompositions inside
  `𝓜`;
* `thm_F_A`, `thm_F_B`, `thm_F_C`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K A M : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup M] [Module K M]

/-- the restriction of an action to an invariant subspace -/
def resB (σ : A →ₗ[K] End K M) (P : Submodule K M) (hP : ∀ x, ∀ u ∈ P, σ x u ∈ P) :
    A →ₗ[K] End K P where
  toFun x := (σ x).restrict (hP x)
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

@[simp] lemma resB_apply (σ : A →ₗ[K] End K M) (P : Submodule K M) (hP) (x : A) (u : P) :
    ((resB σ P hP x u : P) : M) = σ x u := rfl

lemma isBimod_res {δ : K} {μ : Mult K A} {ℓ r : A →ₗ[K] End K M} (h : IsBimod δ μ ℓ r)
    (P : Submodule K M) (hP : IsInv ℓ r P) :
    IsBimod δ μ (resB ℓ P fun x u hu => (hP x u hu).1) (resB r P fun x u hu => (hP x u hu).2) := by
  set ℓ' := resB ℓ P fun x u hu => (hP x u hu).1
  set r' := resB r P fun x u hu => (hP x u hu).2
  -- the inclusion `𝔄 ⊕ P → 𝔄 ⊕ 𝓜` is an injective homomorphism
  let f : A × P →ₗ[K] A × M := LinearMap.prodMap LinearMap.id P.subtype
  have finj : Function.Injective f := fun a b hab => by
    simp only [f, LinearMap.prodMap_apply, LinearMap.id_apply, Prod.mk.injEq] at hab
    exact Prod.ext hab.1 (Subtype.ext hab.2)
  have fmul : ∀ p q, f (splitExt μ ℓ' r' p q) = splitExt μ ℓ r (f p) (f q) := by
    intro p q; ext <;> simp [f, ℓ', r']
  refine ⟨fun x y z => finj ?_, fun x y z => finj ?_⟩
  · simp only [map_sub, map_smul, fmul]; exact h.1 _ _ _
  · simp only [fmul]; exact h.2 _ _ _

variable {ℓ r : A →ₗ[K] End K M}

/-- irreducible invariant subspaces, as in `prop:bimodN` -/
def IsIrredInv (ℓ r : A →ₗ[K] End K M) (N : Submodule K M) : Prop :=
  N ≠ ⊥ ∧ IsInv ℓ r N ∧ ∀ N' ≤ N, IsInv ℓ r N' → N' = ⊥ ∨ N' = N

/-- transporting a decomposition of an invariant subspace `P` into `𝓜` -/
lemma decomp_map (P : Submodule K M) (hP : IsInv ℓ r P) {s : Set (Submodule K P)}
    (hi : sSupIndep s) (ht : sSup s = ⊤)
    (hirr : ∀ N ∈ s, IsIrredInv (resB ℓ P fun x u hu => (hP x u hu).1)
      (resB r P fun x u hu => (hP x u hu).2) N) :
    sSupIndep (Submodule.map P.subtype '' s) ∧ sSup (Submodule.map P.subtype '' s) = P ∧
      ∀ N ∈ Submodule.map P.subtype '' s, IsIrredInv ℓ r N := by
  have finj : Function.Injective P.subtype := Subtype.val_injective
  have hsup : ∀ t : Set (Submodule K P), sSup (Submodule.map P.subtype '' t) =
      Submodule.map P.subtype (sSup t) := fun t => by
    rw [(Submodule.gc_map_comap P.subtype).l_sSup, sSup_image]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    have himg : Submodule.map P.subtype '' s \ {Submodule.map P.subtype a} =
        Submodule.map P.subtype '' (s \ {a}) := by
      ext b; constructor
      · rintro ⟨⟨c, hc, rfl⟩, hne⟩
        exact ⟨c, ⟨hc, fun e => hne (by rw [Set.mem_singleton_iff.1 e]; rfl)⟩, rfl⟩
      · rintro ⟨c, ⟨hc, hne⟩, rfl⟩
        exact ⟨⟨c, hc, rfl⟩, fun e => hne (Submodule.map_injective_of_injective finj e)⟩
    rw [himg, hsup, disjoint_iff, ← Submodule.map_inf _ finj, disjoint_iff.1 (hi ha),
      Submodule.map_bot]
  · rw [hsup, ht, Submodule.map_top, Submodule.range_subtype]
  · rintro _ ⟨N, hN, rfl⟩
    obtain ⟨hne, hinv, hmin⟩ := hirr N hN
    refine ⟨fun h0 => hne ?_, fun x u hu => ?_, fun N' hle hN' => ?_⟩
    · exact Submodule.map_injective_of_injective finj (by rw [h0, Submodule.map_bot])
    · obtain ⟨w, hw, rfl⟩ := hu
      exact ⟨⟨_, (hinv x w hw).1, rfl⟩, ⟨_, (hinv x w hw).2, rfl⟩⟩
    · have hNP : N' ≤ P := hle.trans (Submodule.map_subtype_le _ _)
      have hc : IsInv (resB ℓ P fun x u hu => (hP x u hu).1) (resB r P fun x u hu => (hP x u hu).2)
          (Submodule.comap P.subtype N') := fun x u hu =>
        ⟨(hN' x u hu).1, (hN' x u hu).2⟩
      have hcle : Submodule.comap P.subtype N' ≤ N := fun u hu => by
        obtain ⟨w, hw, hwu⟩ := hle hu
        rwa [← Subtype.ext hwu]
      have hmap : Submodule.map P.subtype (Submodule.comap P.subtype N') = N' := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.2 hNP]
      rcases hmin _ hcle hc with h0 | h0
      · left; rw [← hmap, h0, Submodule.map_bot]
      · right; rw [← hmap, h0]

end DNov

namespace DNov

open Module

variable {K F M : Type*} [Field K] [CharZero K] [Field F] [Algebra K F] [AddCommGroup M] [Module K M]
  {d : F} {ℓ r : (F × F) →ₗ[K] End K M}

/-- **Theorem `thm:F` (C)** for `𝐍(𝓕, d)`: every superbimodule over `𝐍(𝓕, d)` (regarded as a
superalgebra with zero odd part) is a direct sum of irreducible graded sub-superbimodules -/
theorem thm_F_C (hd : d ≠ 0) {M0 M1 : Submodule K M} (hc : IsCompl M0 M1)
    (hp : ∀ x, ∀ i : ZMod 2, ∀ u ∈ (if i = 0 then M0 else M1),
      ℓ x u ∈ (if i = 0 then M0 else M1) ∧ r x u ∈ (if i = 0 then M0 else M1))
    (hS : IsDNovSuper (-1 : K) (sGrading (NF (K := K) F d) ℓ r M0 M1 hc hp)) :
    ∃ s : Set (Submodule K M), sSupIndep s ∧ sSup s = ⊤ ∧ ∀ N ∈ s, N ≠ ⊥ ∧
      IsGrSub ℓ r M0 M1 N ∧ ∀ N' ≤ N, IsGrSub ℓ r M0 M1 N' → N' = ⊥ ∨ N' = N := by
  have hB := (sbimod_iff hc hp (-1 : K)).1 hS
  have part : ∀ P : Submodule K M, IsInv ℓ r P → ∃ s : Set (Submodule K M), sSupIndep s ∧
      sSup s = P ∧ ∀ N ∈ s, IsIrredInv ℓ r N := by
    intro P hP
    obtain ⟨s', hi, ht, hirr⟩ := prop_bimodN_sum (isBimod_res hB P hP) hd
    exact ⟨_, decomp_map P hP hi ht hirr⟩
  obtain ⟨s0, i0, t0, r0⟩ := part M0 (M0_inv hp)
  obtain ⟨s1, i1, t1, r1⟩ := part M1 (M1_inv hp)
  exact sbimod_sum hc i0 t0 r0 i1 t1 r1

/-- **Theorem `thm:F` (C)**, irreducible superbimodules (for any algebra with zero odd part): they
are irreducible bimodules concentrated in the even or in the odd part -/
theorem thm_F_C_irred {M0 M1 : Submodule K M} (hc : IsCompl M0 M1)
    (hp : ∀ x, ∀ i : ZMod 2, ∀ u ∈ (if i = 0 then M0 else M1),
      ℓ x u ∈ (if i = 0 then M0 else M1) ∧ r x u ∈ (if i = 0 then M0 else M1))
    (hne : (⊤ : Submodule K M) ≠ ⊥) (hirr : ∀ N, IsGrSub ℓ r M0 M1 N → N = ⊥ ∨ N = ⊤) :
    (M0 = ⊤ ∨ M1 = ⊤) ∧ IsIrredBimod ℓ r :=
  sbimod_irred hc hp hne hirr

end DNov
