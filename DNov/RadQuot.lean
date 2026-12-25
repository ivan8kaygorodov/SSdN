import DNov.MinBicom

/-!
# §3: Theorem B (B), the explicit isomorphism `𝔄/Rad(𝔄) ≅ ⨁_λ 𝔅_λ/𝓘_λ` (`δ ∉ {0,1}`),
each summand `≅ ℂ` or (`δ = −1`) `𝐒₂`
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

/-- the coordinatewise product on `∏ W i` -/
def piMult {K : Type*} [Field K] {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module K (W i)] (ν : ∀ i, Mult K (W i)) : Mult K (∀ i, W i) :=
  LinearMap.mk₂ K (fun x y i => ν i (x i) (y i))
    (by intros; funext; simp) (by intros; funext; simp)
    (by intros; funext; simp) (by intros; funext; simp)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [IsAlgClosed K]
  [FiniteDimensional K V] [CharZero K] {δ : K} {μ : Mult K V} {G : Grading μ}
  (h : IsDNovSuper δ G) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1)

/-- the class key of a representative -/
noncomputable def SKr (l : repSys h hδ0) :=
  classKey hδ0 (repSys_spec h hδ0 l.2).2.1 ((mem_sroots h).1 (repSys_spec h hδ0 l.2).1)
    (repSys_spec h hδ0 l.2).2.2.1 hδ1

lemma zero_notMem_cls (l : repSys h hδ0) : (0 : Module.Dual K (G.part 0)) ∉ clsC (δ := δ) l.1 := by
  rintro ⟨n, hn⟩
  simp only at hn
  apply (repSys_spec h hδ0 l.2).2.2.1
  have := congrArg (fun f => δ ^ n • f) hn
  simpa [smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hδ0)] using this

lemma cls_le_compl {l m : repSys h hδ0} (hne : m ≠ l) :
    clsB (μ := μ) (clsC (δ := δ) m.1) ≤ clsB (μ := μ) (clsC (δ := δ) l.1)ᶜ :=
  biSup_mono fun κ hκ hκl =>
    Set.disjoint_left.1 (repSys_disjoint h hδ0 m.2 l.2 (fun e => hne (Subtype.ext e))) hκ hκl

lemma A0_le_compl (l : repSys h hδ0) :
    prsD μ (G.part 0) 0 ≤ clsB (μ := μ) (clsC (δ := δ) l.1)ᶜ :=
  le_biSup (prsD μ (G.part 0)) (show (0 : Module.Dual K (G.part 0)) ∈ (clsC (δ := δ) l.1)ᶜ from
    zero_notMem_cls h hδ0 l)

/-- `x − Σ_λ p_λ(x) ∈ 𝔄₀` -/
lemma sub_sum_pC_mem (x : V) :
    x - ∑ l : repSys h hδ0, pC h (clsC (δ := δ) l.1) x ∈ prsD μ (G.part 0) 0 := by
  classical
  have hx : x ∈ (⊤ : Submodule K V) := trivial
  rw [← (thm_B_decomp h hδ0).1] at hx
  induction hx using Submodule.iSup_induction' with
  | mem o y hy =>
    cases o with
    | none =>
      have : ∀ l : repSys h hδ0, pC h (clsC (δ := δ) l.1) y = 0 := fun l =>
        pC_of_memc h _ (A0_le_compl h hδ0 l hy)
      simpa [this] using hy
    | some m =>
      have hym : y ∈ clsB (μ := μ) (clsC (δ := δ) m.1) := hy
      rw [Finset.sum_eq_single m, pC_of_mem h _ hym, sub_self]
      · exact Submodule.zero_mem _
      · intro l _ hl; exact pC_of_memc h _ (cls_le_compl h hδ0 (l := l) (m := m) (Ne.symm hl) hym)
      · intro hm; exact absurd (Finset.mem_univ m) hm
  | zero => simp
  | add a b _ _ ha hb =>
    have e : a + b - ∑ l : repSys h hδ0, pC h (clsC (δ := δ) l.1) (a + b) =
        (a - ∑ l : repSys h hδ0, pC h (clsC (δ := δ) l.1) a) +
          (b - ∑ l : repSys h hδ0, pC h (clsC (δ := δ) l.1) b) := by
      simp only [map_add, Finset.sum_add_distrib]; abel
    rw [e]; exact Submodule.add_mem _ ha hb

/-- the map `𝔄 → ∏_λ 𝔅_λ/𝓘_λ` -/
noncomputable def qMap : V →ₗ[K] ∀ l : repSys h hδ0, Bc (μ := μ) (δ := δ) l.1 ⧸ (SKr h hδ0 hδ1 l).I :=
  LinearMap.pi fun l => (SKr h hδ0 hδ1 l).I.mkQ ∘ₗ
    (pC h (clsC (δ := δ) l.1)).codRestrict (Bc (μ := μ) (δ := δ) l.1) (pC_mem h _)

lemma qMap_apply (x : V) (l : repSys h hδ0) :
    qMap h hδ0 hδ1 x l = Submodule.Quotient.mk ⟨pC h (clsC (δ := δ) l.1) x, pC_mem h _ x⟩ := rfl

lemma qMap_ker : LinearMap.ker (qMap h hδ0 hδ1) = Rad h := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · intro hx
    have hall : ∀ l : repSys h hδ0, pC h (clsC (δ := δ) l.1) x ∈ IclsR h hδ0 hδ1 l := by
      intro l
      have := congrFun hx l
      rw [qMap_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero] at this
      exact ⟨_, this, rfl⟩
    have e : x = (x - ∑ l : repSys h hδ0, pC h (clsC (δ := δ) l.1) x) +
        ∑ l : repSys h hδ0, pC h (clsC (δ := δ) l.1) x := by abel
    rw [e]
    refine Submodule.add_mem _ (le_Rad h (A0_rootNull h hδ0) (sub_sum_pC_mem h hδ0 x))
      (Submodule.sum_mem _ fun l _ => le_Rad h (Icls_rootNull _ _ _ _ _) (hall l))
  · intro hx
    funext l
    have hspec := repSys_spec h hδ0 l.2
    have := (Rad_iff h hδ0 hδ1 x).1 hx l.1 hspec.2.1 ((mem_sroots h).1 hspec.1) hspec.2.2.1
    obtain ⟨u, hu, hue⟩ := this
    rw [qMap_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero]
    have e : (⟨pC h _ x, pC_mem h _ x⟩ : Bc (μ := μ) (δ := δ) l.1) = u := Subtype.ext hue.symm
    rw [e]; exact hu

lemma qMap_surj : Function.Surjective (qMap h hδ0 hδ1) := by
  classical
  intro y
  choose b hb using fun l => Submodule.Quotient.mk_surjective _ (y l)
  refine ⟨∑ m, (b m : V), funext fun l => ?_⟩
  rw [qMap_apply, ← hb l]
  congr 1
  apply Subtype.ext
  show pC h _ (∑ m, (b m : V)) = b l
  rw [map_sum, Finset.sum_eq_single l, pC_of_mem h _ (b l).2]
  · intro m _ hm; exact pC_of_memc h _ (cls_le_compl h hδ0 (l := l) (m := m) hm (b m).2)
  · intro hl; exact absurd (Finset.mem_univ l) hl

lemma qMap_mul (x y : V) :
    qMap h hδ0 hδ1 (μ x y) = piMult (fun l => quotMult _ _ (SKr h hδ0 hδ1 l).I_ideal)
      (qMap h hδ0 hδ1 x) (qMap h hδ0 hδ1 y) := by
  funext l
  have hspec := repSys_spec h hδ0 l.2
  have hC1 := clsC_hC1 (h := h) (l := l.1) hδ0
  have hC2 := clsC_hC2 (h := h) hδ0 hspec.2.1
  show qMap h hδ0 hδ1 (μ x y) l = quotMult _ _ (SKr h hδ0 hδ1 l).I_ideal (qMap h hδ0 hδ1 x l) (qMap h hδ0 hδ1 y l)
  rw [qMap_apply, qMap_apply, qMap_apply, quotMult_mk]
  congr 1
  exact Subtype.ext (pC_mul h _ hC1 hC2 x y)

/-- the linear isomorphism `𝔄/Rad → ∏_λ 𝔅_λ/𝓘_λ` -/
noncomputable def radEquiv :
    (V ⧸ Rad h) ≃ₗ[K] (∀ l : repSys h hδ0, Bc (μ := μ) (δ := δ) l.1 ⧸ (SKr h hδ0 hδ1 l).I) :=
  (Submodule.quotEquivOfEq _ _ (qMap_ker h hδ0 hδ1)).symm.trans
    (LinearMap.quotKerEquivOfSurjective _ (qMap_surj h hδ0 hδ1))

lemma radEquiv_mk (z : V) : radEquiv h hδ0 hδ1 (Submodule.Quotient.mk z) = qMap h hδ0 hδ1 z := rfl

/-- **Theorem B** (B), explicit form (`δ ∉ {0,1}`): `𝔄/Rad(𝔄) ≅ ∏_λ 𝔅_λ/𝓘_λ` over a system of
representatives; each factor is `≅ ℂ` or (`δ = −1`) `≅ 𝐒₂` by `thm_B_class` -/
theorem thm_B_quot :
    Isom (quotMult μ (Rad h) (Rad_ideal h).1)
      (piMult fun l : repSys h hδ0 => quotMult _ _ (SKr h hδ0 hδ1 l).I_ideal) := by
  refine ⟨⟨radEquiv h hδ0 hδ1, fun x y => ?_⟩⟩
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  induction y using Submodule.Quotient.induction_on with | H y => ?_
  rw [quotMult_mk]
  refine (radEquiv_mk h hδ0 hδ1 (μ x y)).trans ((qMap_mul h hδ0 hδ1 x y).trans ?_)
  exact congrArg₂ (fun a b => piMult (fun l : repSys h hδ0 => quotMult _ _ (SKr h hδ0 hδ1 l).I_ideal) a b)
    (radEquiv_mk h hδ0 hδ1 x).symm (radEquiv_mk h hδ0 hδ1 y).symm

end DNov
