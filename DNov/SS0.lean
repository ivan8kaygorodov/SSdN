import DNov.ThmD

/-!
# §4.1: Proposition `prop:ss0` — a semisimple bicommutative superalgebra is `≅ 𝐖_r(𝐕)`
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [IsAlgClosed K] [FiniteDimensional K V]
  [CharZero K] {μ : Mult K V} {G : Grading μ}

/-- `𝐖(𝐕)` with coordinates indexed by a type `ι`: `(a,v)(c,w) = ((a+v)·c, 0)` -/
def WAlgI (ι : Type*) (Vs : Submodule K (ι → K)) : Mult K ((ι → K) × Vs) :=
  LinearMap.mk₂ K (fun x y => ((x.1 + (x.2 : ι → K)) * y.1, 0))
    (by intros; ext <;> simp [add_mul] <;> ring) (by intros; ext <;> simp <;> ring)
    (by intros; ext <;> simp [mul_add]) (by intros; ext <;> simp [mul_left_comm])

@[simp] lemma WAlgI_apply {ι : Type*} {Vs : Submodule K (ι → K)} (x y : (ι → K) × Vs) :
    WAlgI ι Vs x y = ((x.1 + (x.2 : ι → K)) * y.1, 0) := rfl

variable (h : IsDNovSuper (0 : K) G)

lemma nz_prop {l} (hl : l ∈ nzRoots h) : prsD μ (G.part 0) l ≠ ⊥ ∧ l ≠ 0 := by
  simp only [nzRoots, Finset.mem_filter] at hl
  exact ⟨(mem_sroots h).1 hl.1, hl.2⟩

/-- `λ_l` and `ψ_l` -/
noncomputable def lamL (l : nzRoots h) : V →ₗ[K] K := lext G l.1
noncomputable def psiL (l : nzRoots h) : V →ₗ[K] K := (lext G l.1).comp (R μ (zOf l.1 : V))

lemma psiL_eq (l : nzRoots h) (x : V) : psiL h l x = psi l.1 (zOf l.1) x := rfl

lemma lamL_mul (l : nzRoots h) (x y : V) :
    lamL h l (μ x y) = psiL h l x * lamL h l y ∧ psiL h l (μ x y) = psiL h l x * lamL h l y :=
  lem_psi_B h l.1 (nz_prop h l.2).1 (zOf l.1) (zOf_spec (nz_prop h l.2).2) x y

/-- `𝐕 = {ψ(x) − λ(x)}` -/
noncomputable def Vss : Submodule K (nzRoots h → K) :=
  LinearMap.range (LinearMap.pi fun l => psiL h l - lamL h l)

/-- `Θ(x) = (λ(x), ψ(x) − λ(x))` -/
noncomputable def Theta : V →ₗ[K] (nzRoots h → K) × Vss h :=
  LinearMap.prod (LinearMap.pi fun l => lamL h l)
    ((LinearMap.pi fun l => psiL h l - lamL h l).rangeRestrict)

lemma Theta_fst (x : V) (l : nzRoots h) : (Theta h x).1 l = lamL h l x := rfl
lemma Theta_snd (x : V) (l : nzRoots h) : ((Theta h x).2 : nzRoots h → K) l = psiL h l x - lamL h l x := rfl

/-- **Proposition `prop:ss0`.** A semisimple finite-dimensional bicommutative superalgebra has zero odd
part and is isomorphic to `𝐖_r(𝐕)`, `r` = number of nonzero roots. -/
theorem prop_ss0 (hss : IsSemisimpleS G) : G.part 1 = ⊥ ∧ Isom μ (WAlgI (nzRoots h) (Vss h)) := by
  classical
  obtain ⟨hgr, hodd, hrn, -, -⟩ := thm_C h
  have hcl : ∀ x ∈ RadB h, ∀ y ∈ RadB h, μ x y ∈ RadB h := fun x hx y _ => (hgr.1 y x hx).2
  have hR0 : RadB h = ⊥ := by
    rw [eq_bot_iff, ← Rad_eq_bot_of_ss h hss]
    exact (Rad_largest h).2.2 _ hgr (hrn hcl)
  refine ⟨eq_bot_iff.2 (hR0 ▸ hodd), ?_⟩
  -- injectivity of `Θ`
  have hker : ∀ x, (∀ l, lamL h l x = 0 ∧ psiL h l x = 0) → x = 0 := by
    intro x hx
    have : x ∈ RadB h := by
      rw [RadB, LinearMap.mem_ker]
      funext l
      have h1 : lext G l.1 x = 0 := (hx l).1
      have h2 : ((lext G l.1).comp (R μ (zOf l.1 : V))) x = 0 := (hx l).2
      show (lext G l.1 x, ((lext G l.1).comp (R μ (zOf l.1 : V)) - lext G l.1) x) = 0
      rw [LinearMap.sub_apply, h1, h2, sub_zero]; rfl
    rwa [hR0, Submodule.mem_bot] at this
  -- the elements `f_l`
  have hf : ∀ l : nzRoots h, ∃ f : V, ∀ l', lamL h l' f = (if l' = l then 1 else 0) ∧
      psiL h l' f = (if l' = l then 1 else 0) := by
    intro l
    obtain ⟨hlb, hl0⟩ := nz_prop h l.2
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlb
    have hidl : ∀ l' : nzRoots h, IsGradedIdeal G (prsD μ (G.part 0) l'.1) := fun l' => by
      have := lem_sroot_ideal h {l'.1} fun κ0 hκ0 _ κ hκ _ => by
        simp only [Set.mem_singleton_iff] at hκ0 hκ; subst hκ0
        simpa using (nz_prop h l'.2).2
      simpa using this
    -- components of `u` in the other coordinates vanish
    have hoth : ∀ l' : nzRoots h, l' ≠ l → lamL h l' u = 0 ∧ psiL h l' u = 0 := by
      intro l' hne
      obtain ⟨w, hw, hw0, ⟨iw, hiw⟩, hwe⟩ := lem_snil_eigvec h l'.1 (nz_prop h l'.2).1
      have hd : Disjoint (prsD μ (G.part 0) l'.1) (prsD μ (G.part 0) l.1) :=
        (prs_decomp (pcomm_even h)).2.1.pairwiseDisjoint (fun e => hne (Subtype.ext e))
      constructor
      · have h1 : μ w u ∈ prsD μ (G.part 0) l'.1 := ((hidl l').1 u w hw).2
        have h2 : μ w u ∈ prsD μ (G.part 0) l.1 := ((hidl l).1 w u hu).1
        have := Submodule.disjoint_def.1 hd _ h1 h2
        rw [hwe] at this
        exact (smul_eq_zero.1 this).resolve_right hw0
      · have h1 : μ u w ∈ prsD μ (G.part 0) l'.1 := ((hidl l').1 u w hw).1
        have h2 : μ u w ∈ prsD μ (G.part 0) l.1 := ((hidl l).1 w u hu).2
        have := Submodule.disjoint_def.1 hd _ h1 h2
        rw [lem_psi_A h l'.1 (zOf l'.1) (zOf_spec (nz_prop h l'.2).2) hiw hwe u] at this
        rw [psiL_eq]
        exact (smul_eq_zero.1 this).resolve_right hw0
    have hpl : psiL h l u = lamL h l u := by
      rw [psiL_eq]; exact lem_psi_D h l.1 hlb (zOf l.1) (zOf_spec hl0) hu
    have hlu : lamL h l u ≠ 0 := by
      intro h0
      apply hu0
      refine hker u fun l' => ?_
      by_cases he : l' = l
      · subst he; exact ⟨h0, by rw [hpl, h0]⟩
      · exact hoth l' he
    refine ⟨(lamL h l u)⁻¹ • u, fun l' => ?_⟩
    by_cases he : l' = l
    · subst he; simp [hpl, hlu]
    · simp [he, (hoth l' he).1, (hoth l' he).2]
  choose f hfspec using hf
  -- `Θ` is bijective and multiplicative
  have hinj : Function.Injective (Theta h) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    refine hker x fun l => ?_
    have a1 : lamL h l x = 0 := by rw [← Theta_fst, hx]; rfl
    have a2 : psiL h l x - lamL h l x = 0 := by rw [← Theta_snd, hx]; rfl
    exact ⟨a1, by rw [a1, sub_zero] at a2; exact a2⟩
  have hsurj : Function.Surjective (Theta h) := by
    rintro ⟨a, ⟨v, y, rfl⟩⟩
    refine ⟨y - ∑ l, lamL h l y • f l + ∑ l, a l • f l, ?_⟩
    have hlam : ∀ l', lamL h l' (y - ∑ l, lamL h l y • f l + ∑ l, a l • f l) = a l' := by
      intro l'
      simp only [map_add, map_sub, map_sum, map_smul, smul_eq_mul, (hfspec _ _).1, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring
    have hpsi2 : ∀ l', psiL h l' (y - ∑ l, lamL h l y • f l + ∑ l, a l • f l) - a l' =
        psiL h l' y - lamL h l' y := by
      intro l'
      simp only [map_add, map_sub, map_sum, map_smul, smul_eq_mul, (hfspec _ _).1, (hfspec _ _).2,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring
    refine Prod.ext (funext fun l => by rw [Theta_fst, hlam]) (Subtype.ext (funext fun l => ?_))
    rw [Theta_snd, hlam l, hpsi2]; rfl
  refine ⟨⟨LinearEquiv.ofBijective (Theta h) (show Function.Bijective _ from ⟨hinj, hsurj⟩),
    fun x y => ?_⟩⟩
  simp only [LinearEquiv.ofBijective_apply]
  refine Prod.ext (funext fun l => ?_) (Subtype.ext (funext fun l => ?_))
  · rw [Theta_fst, (lamL_mul h l x y).1]
    simp only [WAlgI_apply, Pi.mul_apply, Pi.add_apply, Theta_fst, Theta_snd]; ring
  · rw [Theta_snd, (lamL_mul h l x y).1, (lamL_mul h l x y).2, sub_self]
    simp

end DNov
