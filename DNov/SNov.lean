import DNov.QuotSuper

/-!
# §3.1: Lemma `lem:snov`

A finite-dimensional Novikov superalgebra with only one root `λ ≠ 0`: `𝓜 = 𝔅₁ ⊕ ker(λ|_{𝔅₀})` is the
unique maximal graded ideal, it is right nilpotent and `𝔅/𝓜 ≅ ℂ`.

The proof (as in the paper) applies Theorem A to `𝔅/𝓜'` for a maximal graded ideal `𝓜'`, hence uses
the theorem of Liu, Pei and Xia [lpx19], an explicit hypothesis `hlpx`.
-/

set_option linter.unusedSectionVars false

universe u

namespace DNov

open Module Module.End

variable {K : Type u} {V : Type u} [Field K] [AddCommGroup V] [Module K V] [IsAlgClosed K]
  [FiniteDimensional K V] [CharZero K] {μ : Mult K V} {G : Grading μ}

/-- the cited theorem of Liu, Pei and Xia [lpx19] -/
def LPX (K : Type u) [Field K] : Prop :=
  ∀ (W : Type u) [AddCommGroup W] [Module K W] [FiniteDimensional K W] (ν : Mult K W) (H : Grading ν),
    IsDNovSuper (1 : K) H → IsSimpleSuper H → H.part 1 = ⊥

variable (h : IsDNovSuper (1 : K) G) (l : Module.Dual K (G.part 0))
  (hroot : ∀ κ ∈ sroots h, κ = l) (hl0 : l ≠ 0) (hlr : l ∈ sroots h)

include hroot in
lemma snov_top : prsD μ (G.part 0) l = ⊤ := by
  rw [eq_top_iff]; intro x _
  rw [sum_piS h x]
  exact Submodule.sum_mem _ fun κ hκ => by rw [← hroot κ hκ]; exact piS_mem h κ x

include hroot in
lemma snov_unit {x : V} (hx : x ∈ G.part 0) (hlx : l ⟨x, hx⟩ ≠ 0) : IsUnit (R μ x) := by
  have hN : IsNilpotent (R μ x - l ⟨x, hx⟩ • (1 : End K V)) :=
    ⟨maxGenEigenspaceIndex (R μ x) (l ⟨x, hx⟩), LinearMap.ext fun v => by
      have hv : v ∈ prs μ (G.part 0) l := (snov_top h l hroot ▸ Submodule.mem_top : v ∈ prsD μ (G.part 0) l)
      have := (Submodule.mem_iInf _).1 hv ⟨x, hx⟩
      simpa using pow_sub_index_eq_zero (R μ x) (l ⟨x, hx⟩) this⟩
  have e : R μ x = l ⟨x, hx⟩ • (1 : End K V) + (R μ x - l ⟨x, hx⟩ • (1 : End K V)) := by abel
  rw [e]
  have hu : IsUnit (l ⟨x, hx⟩ • (1 : End K V)) :=
    ⟨⟨l ⟨x, hx⟩ • 1, (l ⟨x, hx⟩)⁻¹ • 1, by rw [smul_mul_smul_comm, mul_inv_cancel₀ hlx, one_mul, one_smul],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hlx, one_mul, one_smul]⟩, rfl⟩
  exact hN.isUnit_add_left_of_commute hu (Commute.smul_right (Commute.one_right _) _)

include hroot in
/-- every graded ideal `≠ 𝔅` lies in `ker λ` -/
lemma snov_le_ker {J : Submodule K V} (hJ : IsGradedIdeal G J) (hne : J ≠ ⊤) :
    J ≤ LinearMap.ker (lext G l) := by
  intro x hx
  obtain ⟨x0, h0, x1, h1, rfl⟩ := G.exists_decomp x
  obtain ⟨hx0, -⟩ := comp_mem hJ.2 hx h0 h1 rfl
  rw [LinearMap.mem_ker, map_add, lext_odd l h1, add_zero,
    show lext G l x0 = l ⟨x0, h0⟩ from lext_even l ⟨x0, h0⟩]
  by_contra hne'
  apply hne
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨u, rfl⟩ := ((Module.End.isUnit_iff _).1 (snov_unit h l hroot h0 hne')).2 v
  exact (hJ.1 u x0 hx0).1

include hroot hl0 hlr in
/-- **Lemma `lem:snov`.** -/
theorem lem_snov (hlpx : LPX K) :
    IsGradedIdeal G (LinearMap.ker (lext G l)) ∧
    (∀ J, IsGradedIdeal G J → J ≠ ⊤ → J ≤ LinearMap.ker (lext G l)) ∧
    ∃ hI : IsGradedIdeal G (LinearMap.ker (lext G l)),
      IsRightNil (subMult μ _ (rootNull_closed hI)) ∧ Isom (quotMult μ _ hI.1) (mulK K) := by
  -- a maximal graded ideal
  have hV : (⊤ : Submodule K V) ≠ ⊥ := by
    intro h0; apply (mem_sroots h).1 hlr; rw [eq_bot_iff]; intro x _
    have : x ∈ (⊤ : Submodule K V) := trivial
    rwa [h0] at this
  obtain ⟨M', ⟨hM'g, hM'ne⟩, hM'max⟩ := set_has_maximal_iff_noetherian.2 inferInstance
    {J : Submodule K V | IsGradedIdeal G J ∧ J ≠ ⊤}
    ⟨⊥, ⟨⟨fun _ _ hy => by rw [Submodule.mem_bot] at hy; subst hy; simp, by simp⟩, hV.symm⟩⟩
  have hmax : ∀ J, IsGradedIdeal G J → M' ≤ J → J = M' ∨ J = ⊤ := by
    intro J hJ hle
    by_cases ht : J = ⊤
    · exact Or.inr ht
    · left
      by_contra hne
      exact hM'max J ⟨hJ, ht⟩ (lt_of_le_of_ne hle (Ne.symm hne))
  obtain ⟨p, hp⟩ : ∃ p : G.part 0, l p ≠ 0 := by
    by_contra hc; push Not at hc; exact hl0 (LinearMap.ext hc)
  have hsq : quotMult μ M' hM'g.1 ≠ 0 := by
    intro h0
    apply hM'ne
    refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨u, rfl⟩ := ((Module.End.isUnit_iff _).1 (snov_unit h l hroot p.2 hp)).2 v
    have := congrArg (fun f => f (Submodule.Quotient.mk u) (Submodule.Quotient.mk (p : V))) h0
    simp only [quotMult_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at this
    exact this
  -- Theorem A for the simple quotient
  have hQ := thm_A (isDNovSuper_quot h hM'g) (simpleSuper_quot hM'g hmax hsq)
    fun _ => hlpx _ _ _ (isDNovSuper_quot h hM'g) (simpleSuper_quot hM'g hmax hsq)
  obtain ⟨hQodd, hQiso⟩ := hQ
  have hiso : Isom (quotMult μ M' hM'g.1) (mulK K) := by
    rcases hQiso with h1 | ⟨h1, -⟩
    · exact h1
    · exfalso; have : (2 : K) = 0 := by linear_combination h1
      exact two_ne_zero this
  -- `M' = ker λ`
  have hle := snov_le_ker h l hroot hM'g hM'ne
  have hfin : finrank K (V ⧸ M') = 1 := by
    obtain ⟨φ⟩ := hiso
    rw [φ.e.finrank_eq, Module.finrank_self]
  have hsurj : Function.Surjective (lext G l) := by
    intro a
    refine ⟨(a / l p) • (p : V), ?_⟩
    rw [map_smul, show lext G l (p : V) = l p from lext_even l p, smul_eq_mul, div_mul_cancel₀ _ hp]
  have hker : finrank K (LinearMap.ker (lext G l)) + 1 = finrank K V := by
    have := LinearMap.finrank_range_add_finrank_ker (lext G l)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self] at this
    omega
  have hM' : finrank K (V ⧸ M') + finrank K M' = finrank K V := M'.finrank_quotient_add_finrank
  have heq : M' = LinearMap.ker (lext G l) := Submodule.eq_of_le_of_finrank_le hle (by omega)
  subst heq
  refine ⟨hM'g, fun J hJ hne => snov_le_ker h l hroot hJ hne, hM'g, ?_, hiso⟩
  refine (rightNil_iff_rootNull h hM'g).2 ⟨hM'g, fun κ hκ x hx h0 => ?_⟩
  rw [hroot κ hκ]
  have := hx
  rwa [LinearMap.mem_ker, show lext G l x = l ⟨x, h0⟩ from lext_even l ⟨x, h0⟩] at this

end DNov
