import DNov.SolvOne

/-!
# §4: Corollary `cor:min` for `δ = 0` (bicommutative superalgebras)
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [IsAlgClosed K]
  [FiniteDimensional K V] [CharZero K] {μ : Mult K V} {G : Grading μ}

/-- **Corollary `cor:min`** (`δ = 0`): a minimal graded ideal `𝓘` of a bicommutative superalgebra with
`𝓘² ≠ 0` lies in `𝔄₀` and is `≅ ℂ` -/
theorem cor_min_zero (h : IsDNovSuper (0 : K) G) {I : Submodule K V}
    (hI : IsGradedIdeal G I) (hmin : ∀ J, IsGradedIdeal G J → J ≤ I → J = ⊥ ∨ J = I)
    (hsq : prodSp μ I I ≠ ⊥) :
    I ≤ G.part 0 ∧ Isom (subMult μ I fun x _ y hy => (hI.1 x y hy).1) (mulK K) := by
  classical
  obtain ⟨hRg, hRodd, hRnil, -, -⟩ := thm_C h
  have hsqI : prodSp μ I I = I :=
    ((hmin _ (lem_ss_A h hI) (prodSp_le fun a _ b hb => (hI.1 a b hb).1)).resolve_left hsq)
  have hd : ∀ n, dser μ I n = I := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [dser, ih, hsqI]
  have hI0 : I ≠ ⊥ := fun e => hsq (by rw [e]; exact eq_bot_iff.2 (prodSp_le fun a ha _ _ => by
    rw [Submodule.mem_bot] at ha; simp [ha]))
  -- `𝓘 ⊄ Rad`
  have hnotR : ¬ I ≤ RadB h := by
    intro hle
    have hcl := rootNull_closed hRg
    obtain ⟨n, hn⟩ := hRnil hcl
    have hs : IsSolvableI μ (RadB h) :=
      solvable_of_rightNil hRg.1 ⟨n, by rw [rpowI_eq_map hcl, hn, Submodule.map_bot]⟩
    obtain ⟨m, hm⟩ := hs
    apply hI0; rw [← hd m, eq_bot_iff, ← hm]; exact dser_mono hle m
  obtain ⟨x, hx, hxR⟩ := Set.not_subset.1 hnotR
  obtain ⟨x0, h0, x1, h1, rfl⟩ := G.exists_decomp x
  obtain ⟨c0, c1⟩ := comp_mem' hI.2 hx h0 h1 rfl
  have hx0R : x0 ∉ RadB h := fun hr => hxR (Submodule.add_mem _ hr (hRodd h1))
  -- a root `l` with `φ_l(x₀) ≠ 0`
  have : ∃ l : nzRoots h, phi l.1 (zOf l.1) x0 ≠ 0 := by
    by_contra hc; push Not at hc
    exact hx0R (by rw [RadB, LinearMap.mem_ker]; funext l; exact hc l)
  obtain ⟨⟨l, hlm⟩, hφ⟩ := this
  have hlm' := Finset.mem_filter.1 hlm
  have hl := (mem_sroots h).1 hlm'.1
  have hz := zOf_spec hlm'.2
  set z := zOf l
  -- an even `y ∈ 𝓘` with `λ(y) ≠ 0`
  obtain ⟨y, hyI, hy0, hly⟩ : ∃ y ∈ I, y ∈ G.part 0 ∧ lext G l y ≠ 0 := by
    by_cases hlx : lext G l x0 = 0
    · refine ⟨μ x0 z, (hI.1 _ _ c0).2, by simpa using G.mul_mem 0 0 _ _ h0 z.2, ?_⟩
      rw [(lem_psi_B h l hl z hz x0 z).1, lext_z h l z hz, mul_one]
      intro hp; apply hφ
      ext
      · simp [phi, hlx]
      · show (lext G l ∘ₗ R μ (z : V) - lext G l) x0 = 0
        simp only [LinearMap.sub_apply, LinearMap.comp_apply]
        rw [show lext G l (R μ z x0) = psi l z x0 from rfl, hp, hlx, sub_zero]
    · exact ⟨x0, c0, h0, hlx⟩
  obtain ⟨w, hwl, hw0, ⟨iw, hiw⟩, hwe⟩ := lem_snil_eigvec h l hl
  have hwI : w ∈ I := by
    have : w = (lext G l y)⁻¹ • μ w y := by rw [hwe, smul_smul, inv_mul_cancel₀ hly, one_smul]
    rw [this]; exact Submodule.smul_mem _ _ (hI.1 w y hyI).1
  -- `K w` is a graded ideal, so `𝓘 = K w`
  have hKw : IsGradedIdeal G (K ∙ w) := by
    refine ⟨fun a v hv => ?_, ?_⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      rw [map_smul, map_smul, LinearMap.smul_apply, lem_psi_A h l z hz hiw hwe, hwe]
      exact ⟨Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)),
        Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))⟩
    · refine le_antisymm (fun v hv => ?_) (sup_le inf_le_left inf_le_left)
      rcases Grading.part_cases iw with rfl | rfl
      · exact Submodule.mem_sup_left ⟨hv, by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv; exact Submodule.smul_mem _ _ hiw⟩
      · exact Submodule.mem_sup_right ⟨hv, by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv; exact Submodule.smul_mem _ _ hiw⟩
  have hIw : (K ∙ w) = I := by
    rcases hmin _ hKw ((Submodule.span_singleton_le_iff_mem _ _).2 hwI) with e | e
    · exact absurd e (by simpa using hw0)
    · exact e
  -- `λ(w) ≠ 0`
  have hlw : lext G l w ≠ 0 := by
    intro hlw; apply hsq
    rw [← hIw, eq_bot_iff]
    refine prodSp_le fun a ha b hb => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hb
    simp [hwe, hlw]
  have hwev : w ∈ G.part 0 := by
    rcases Grading.part_cases iw with rfl | rfl
    · exact hiw
    · exact absurd (lext_odd l hiw) hlw
  have hpsiI : ∀ u ∈ I, psi l z u = lext G l u := fun u hu =>
    lem_psi_D h l hl z hz (by
      rw [← hIw] at hu; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
      exact Submodule.smul_mem _ _ hwl)
  refine ⟨by rw [← hIw, Submodule.span_singleton_le_iff_mem]; exact hwev, ?_⟩
  -- `𝓘 ≅ ℂ` via `λ`
  let f : I →ₗ[K] K := (lext G l).comp I.subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    have hu' : (u : V) ∈ K ∙ w := hIw ▸ u.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hu'
    have : lext G l (u : V) = 0 := hu
    rw [← hc, map_smul, smul_eq_mul] at this
    have hc0 : c = 0 := (mul_eq_zero.1 this).resolve_right hlw
    exact (Submodule.mem_bot _).2 (Subtype.ext (by rw [← hc, hc0, zero_smul]; rfl))
  have hsurj : Function.Surjective f := by
    intro a
    refine ⟨⟨(a / lext G l w) • w, Submodule.smul_mem _ _ hwI⟩, ?_⟩
    show lext G l ((a / lext G l w) • w) = a
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hlw]
  exact ⟨⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun u v => by
    show lext G l (μ u v) = lext G l u * lext G l v
    rw [(lem_psi_B h l hl z hz u v).1, hpsiI u u.2]⟩⟩

section bicomC

variable (h : IsDNovSuper (0 : K) G)

include h in
/-- for `δ = 0` and `λ ≠ 0`, `𝔄 𝔄_λ ⊆ 𝔄_λ` -/
lemma left_mem_root {l : Module.Dual K (G.part 0)} (hl0 : l ≠ 0) (y : V) {x : V}
    (hx : x ∈ prsD μ (G.part 0) l) : μ y x ∈ prsD μ (G.part 0) l :=
  mem_of_piS h fun κ hκ => lem_sroot h hκ (by simpa using hl0) y hx

include h in
lemma root_disjoint {l l' : Module.Dual K (G.part 0)} (hne : l ≠ l') {x : V}
    (h1 : x ∈ prsD μ (G.part 0) l) (h2 : x ∈ prsD μ (G.part 0) l') : x = 0 :=
  Submodule.disjoint_def.1 ((prs_indep (pcomm_even h)).pairwiseDisjoint
    (fun e => hne (LinearMap.ext (congrFun e)))) x h1 h2

include h in
/-- **Proposition `prop:bicom` (C)**, the computation of the homomorphisms `φ_i` on the root
subspaces of nonzero roots: `φ_i(u) = λ_i(u) e₁` for `u ∈ 𝔄_{λ_i}`, and `φ_i(𝔄_{λ_j}) = 0` for
`j ≠ i`. Hence the image of `⨁_j 𝔄_{λ_j}` in `𝐍₀₆^r` is `⨁_{i : λ_i(𝔄_{λ_i}) ≠ 0} K e₁ ≅ ℂ^s`. -/
theorem prop_bicom_C {l : Module.Dual K (G.part 0)} (hl : prsD μ (G.part 0) l ≠ ⊥) (hl0 : l ≠ 0)
    (z : G.part 0) (hz : l z = 1) :
    (∀ u ∈ prsD μ (G.part 0) l, phi l z u = (lext G l u, 0)) ∧
    (∀ l' : Module.Dual K (G.part 0), l' ≠ l → l' ≠ 0 →
      ∀ u ∈ prsD μ (G.part 0) l', phi l z u = 0) := by
  refine ⟨fun u hu => ?_, fun l' hne hl'0 u hu => ?_⟩
  · ext
    · rfl
    · show (lext G l ∘ₗ R μ (z : V) - lext G l) u = 0
      simp only [LinearMap.sub_apply, LinearMap.comp_apply]
      rw [show lext G l (R μ z u) = psi l z u from rfl, lem_psi_D h l hl z hz hu, sub_self]
  · obtain ⟨w, hwl, hw0, ⟨iw, hiw⟩, hwe⟩ := lem_snil_eigvec h l hl
    -- `w u ∈ 𝔄_λ ∩ 𝔄_{λ'}` and `u w ∈ 𝔄_λ ∩ 𝔄_{λ'}`
    have h1 : μ w u = 0 := root_disjoint h (Ne.symm hne)
      (prs_invariant (pcomm_even h) _ u hwl) (left_mem_root h hl'0 w hu)
    have h2 : μ u w = 0 := root_disjoint h (Ne.symm hne)
      (left_mem_root h hl0 u hwl) (prs_invariant (pcomm_even h) _ w hu)
    have hlu : lext G l u = 0 := by
      rw [hwe] at h1; exact (smul_eq_zero.1 h1).resolve_right hw0
    have hpu : psi l z u = 0 := by
      rw [lem_psi_A h l z hz hiw hwe] at h2; exact (smul_eq_zero.1 h2).resolve_right hw0
    ext
    · exact hlu
    · show (lext G l ∘ₗ R μ (z : V) - lext G l) u = 0
      simp only [LinearMap.sub_apply, LinearMap.comp_apply]
      rw [show lext G l (R μ z u) = psi l z u from rfl, hpu, hlu, sub_self]

end bicomC

section bicomC2

variable (h : IsDNovSuper (0 : K) G)

include h in
/-- with `𝔄₁ = 0` a superalgebra is an ordinary algebra -/
lemma dnov_of_odd_bot {δ : K} (h' : IsDNovSuper δ G) (hodd : G.part 1 = ⊥) : IsDNov δ μ := by
  have hev : ∀ x, x ∈ G.part 0 := fun x => by
    obtain ⟨x0, h0, x1, h1, rfl⟩ := G.exists_decomp x
    rw [hodd, Submodule.mem_bot] at h1; rw [h1, add_zero]; exact h0
  exact ⟨fun x y z => by simpa [sgn_zero_left] using h'.1 0 0 0 x y z (hev x) (hev y) (hev z),
    fun x y z => by simpa [sgn_zero_left] using h'.2 0 0 0 x y z (hev x) (hev y) (hev z)⟩

/-- the ideal `𝔅 = ⨁_{λ ≠ 0} 𝔄_λ` -/
noncomputable def Bnz : Submodule K V := clsB (μ := μ) {κ : Module.Dual K (G.part 0) | κ ≠ 0}

include h in
lemma Bnz_ideal : IsGradedIdeal G (Bnz (G := G)) :=
  clsB_ideal h _ fun κ0 hκ0 _ κ hκ _ => by
    simp only [Set.mem_setOf_eq, not_not] at hκ hκ0; simpa [hκ] using hκ0

/-- **Proposition `prop:bicom` (C)**, second claim: if `𝔄₁ = 0`, then `𝔄/𝔅` is right nilpotent,
`𝔅 = ⨁_{λ ≠ 0} 𝔄_λ` (hence so is the quotient by `𝔅 + Rad(𝔄)`) -/
theorem prop_bicom_C_quot (hodd : G.part 1 = ⊥) :
    IsRightNil (quotMult μ (Bnz (G := G)) (Bnz_ideal h).1) := by
  classical
  have hd := dnov_of_odd_bot h h hodd
  have hB := (Bnz_ideal h).1
  rw [lem_rnil (RComm.of_dnov (isDNov_quot _ hB hd))]
  intro xq
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ xq
  have hx0 : x ∈ G.part 0 := by
    obtain ⟨x0, h0, x1, h1, rfl⟩ := G.exists_decomp x
    rw [hodd, Submodule.mem_bot] at h1; rw [h1, add_zero]; exact h0
  set N := Module.End.maxGenEigenspaceIndex (R μ x) 0
  have hpow : ∀ (n : ℕ) (v : V), (R (quotMult μ _ hB) (Submodule.Quotient.mk x) ^ n)
      (Submodule.Quotient.mk v) = Submodule.Quotient.mk ((R μ x ^ n) v) := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
      show quotMult μ _ hB (Submodule.Quotient.mk _) (Submodule.Quotient.mk x) = _
      rw [quotMult_mk]; rfl
  refine ⟨N, LinearMap.ext fun vq => ?_⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ vq
  rw [hpow, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨b, hb, v0, hv0, rfl⟩ := Submodule.mem_sup.1
    ((clsB_sup h {κ : Module.Dual K (G.part 0) | κ ≠ 0}).symm ▸ Submodule.mem_top :
      v ∈ clsB (μ := μ) {κ : Module.Dual K (G.part 0) | κ ≠ 0} ⊔ clsB (μ := μ) {κ : Module.Dual K (G.part 0) | κ ≠ 0}ᶜ)
  have hv0' : v0 ∈ prsD μ (G.part 0) 0 := by
    refine (iSup₂_le fun κ hκ => ?_ : clsB (μ := μ) {κ : Module.Dual K (G.part 0) | κ ≠ 0}ᶜ ≤ _) hv0
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at hκ
    rw [hκ]
  have h0 : (R μ x ^ N) v0 = 0 := by
    have := (Submodule.mem_iInf _).1 hv0' ⟨x, hx0⟩
    simpa using pow_index_eq_zero (R μ x) this
  have hbB : ∀ n, (R μ x ^ n) b ∈ Bnz (G := G) := by
    intro n
    induction n with
    | zero => exact hb
    | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact (hB x _ ih).2
  rw [map_add, h0, add_zero]; exact hbB N

end bicomC2

end DNov
