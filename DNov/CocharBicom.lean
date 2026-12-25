import DNov.CocharChain

/-!
# `cor:pibicom`: the cocharacter of the bicommutative variety

The bicommutative variety has the T-ideal `TB = Tgen {x(yz) − y(xz), (xy)z − (xz)y}`. The generic
element `X_k = (b_k, a_k − b_k)` of `𝐖₁(R)`, `R = ℂ[a,b]` (product `(x,y) ↦ ((x₁+x₂)y₁, 0)`), gives
`w(X) = (a^{I(w)} b^{[n]∖I(w)}, 0)`; so `f ↦ (C_I(f))_I` is an `S_n`-equivariant isomorphism of
`P_n(TB)` onto the functions on the nonempty proper subsets (`prop:piW`, `dit_proved`), and
`χ_n = ∑_{k=1}^{n−1} χ_{M_k} = χ_n(𝔄𝔑)` (`prop:ks` (E)).
-/

set_option linter.unusedSectionVars false

namespace DNov

open S2Paper

/-! ### The generic algebra `𝐖₁(R)` -/

/-- `(x, y) ↦ ((x₁ + x₂) y₁, 0)` -/
noncomputable def wm : Mult ℂ (S2Paper.R × S2Paper.R) :=
  LinearMap.mk₂ ℂ (fun x y => ((x.1 + x.2) * y.1, 0))
    (by intro a b c; refine Prod.ext ?_ ?_ <;> simp <;> ring)
    (by intro r a b; refine Prod.ext ?_ ?_ <;> simp [Algebra.smul_def] <;> ring)
    (by intro a b c; refine Prod.ext ?_ ?_ <;> simp <;> ring)
    (by intro r a b; refine Prod.ext ?_ ?_ <;> simp [Algebra.smul_def] <;> ring)

@[simp] lemma wm_apply (x y : S2Paper.R × S2Paper.R) : wm x y = ((x.1 + x.2) * y.1, 0) := rfl

/-- `X_k = (b_k, a_k − b_k)` -/
noncomputable def Xw (k : ℕ) : S2Paper.R × S2Paper.R := (bv k, av k - bv k)

lemma wm_eval : ∀ w : Tr, Tr.ML w →
    (Tr.eval wm Xw w).1 = ∏ k ∈ Tr.vars w, (if k ∈ Tr.IW w then av k else bv k) ∧
    (Tr.eval wm Xw w).1 + (Tr.eval wm Xw w).2 =
      ∏ k ∈ Tr.vars w, (if k ∈ Tr.IW w ∨ k = Tr.hd w then av k else bv k)
  | .leaf k, _ => by
    show (Xw k).1 = _ ∧ (Xw k).1 + (Xw k).2 = _
    rw [Tr.vars, Finset.prod_singleton, Finset.prod_singleton, if_neg (not_mem_IW_leaf k k),
      if_pos (show k ∈ Tr.IW (.leaf k) ∨ k = Tr.hd (.leaf k) from Or.inr rfl)]
    exact ⟨rfl, by simp [Xw]⟩
  | .node u v, ⟨hu, hv, hdj⟩ => by
    obtain ⟨_, hu2⟩ := wm_eval u hu
    obtain ⟨hv1, _⟩ := wm_eval v hv
    have key : (Tr.eval wm Xw (.node u v)).1 =
        ∏ k ∈ Tr.vars (.node u v), (if k ∈ Tr.IW (.node u v) then av k else bv k) := by
      rw [Tr.eval, wm_apply, hu2, hv1, Tr.vars, Finset.prod_union hdj]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun k hk => ?_
        have : k ∈ Tr.IW (.node u v) ↔ k ∈ Tr.IW u ∨ k = Tr.hd u := by
          rw [mem_IW_node]; constructor
          · rintro (h | h | h)
            · exact Or.inr h
            · exact Or.inl h
            · exact absurd (IW_sub v h) (Finset.disjoint_left.1 hdj hk)
          · rintro (h | h)
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
        simp only [this]
      · refine Finset.prod_congr rfl fun k hk => ?_
        have : k ∈ Tr.IW (.node u v) ↔ k ∈ Tr.IW v := by
          rw [mem_IW_node]; constructor
          · rintro (h | h | h)
            · exact absurd (h ▸ Tr.hd_mem u) (Finset.disjoint_right.1 hdj hk)
            · exact absurd (IW_sub u h) (Finset.disjoint_right.1 hdj hk)
            · exact h
          · exact fun h => Or.inr (Or.inr h)
        simp only [this]
    refine ⟨key, ?_⟩
    have h2 : (Tr.eval wm Xw (.node u v)).2 = 0 := rfl
    rw [h2, add_zero, key]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases h : k ∈ Tr.IW (.node u v)
    · simp [h]
    · have h' : k ≠ Tr.hd (.node u v) := fun e => h (e ▸ hd_mem_IW u v)
      simp [h, h']

lemma wm_eval_abT {n : ℕ} {w : Tr} (hw : Tr.ML w) (hv : Tr.vars w = Finset.range n) :
    (Tr.eval wm Xw w).1 = abT n (Tr.IW w) := by
  rw [(wm_eval w hw).1, abT_eq_prod n (hv ▸ IW_sub w), hv]

/-- the generators `X_k ∈ BilAlg wm` -/
noncomputable def aW (k : ℕ) : BilAlg wm := BilAlg.of wm (Xw k)

/-- `f ↦ λ(f(X₀, X₁, …))` -/
noncomputable def EWl : FA →ₗ[ℂ] S2Paper.R where
  toFun f := (BilAlg.toM wm (ev aW f)).1
  map_add' f g := by simp
  map_smul' c f := by simp

lemma EW_psiB {n : ℕ} {g : Tr →₀ ℂ} (hg : IsML n g) :
    EWl (psiB g) = linT n (fun T => CI g T.1) := by
  show (BilAlg.toM wm (ev aW (psiB g))).1 = _
  rw [bil_ev wm aW g]
  have hX : (fun k => BilAlg.toM wm (aW k)) = Xw := rfl
  rw [hX, evalP, Prod.fst_sum, ← sum_powerset_eq_linT n (fun T => CI g T)]
  simp only [Prod.smul_fst]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Tr.IW) (t := (Finset.range n).powerset)
    (fun w hw => Finset.mem_powerset.2 ((hg w hw).2 ▸ IW_sub w))]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [CI, Finset.sum_smul]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨hws, hwT⟩ := Finset.mem_filter.1 hw
  rw [wm_eval_abT (hg w hws).1 (hg w hws).2, hwT]

lemma EW_linT {n : ℕ} {f : FA} (hf : f ∈ Pmult n) :
    EWl f = linT n (fun T => CI (psiB.symm f) T.1) := by
  have := EW_psiB (isML_of_MLOn (isMLOn_of_mem hf))
  rwa [LinearEquiv.apply_symm_apply] at this

/-- `f ↦ (C_I(f))_I` on `P_n` -/
noncomputable def cB (n : ℕ) : Pmult n →ₗ[ℂ] (PS n → ℂ) where
  toFun f T := CI (psiB.symm (f : FA)) T.1
  map_add' f g := linT_inj n (by
    rw [map_add, ← EW_linT f.2, ← EW_linT g.2, ← EW_linT (f + g).2]; simp)
  map_smul' c f := linT_inj n (by
    rw [map_smul, ← EW_linT f.2, ← EW_linT (c • f).2]; simp)

/-- `(z₁, z₂) ↦ (θ z₁, θ z₂)` as an endomorphism of `𝐖₁(R)` -/
noncomputable def WTheta (θ : S2Paper.R →ₐ[ℂ] S2Paper.R) : BilAlg wm →ₙₐ[ℂ] BilAlg wm where
  toFun z := BilAlg.of wm (pmap θ (BilAlg.toM wm z))
  map_smul' c z := by simp
  map_zero' := by simp
  map_add' x y := by simp
  map_mul' x y := by
    apply BilAlg.ext_toM
    simp only [BilAlg.toM_of, BilAlg.toM_mul]
    ext <;> simp [pmap]

lemma EW_ren {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : FA) :
    EWl (ren σ f) = MvPolynomial.rename (pairPerm σ) (EWl f) := by
  set θ : S2Paper.R →ₐ[ℂ] S2Paper.R := MvPolynomial.rename (pairPerm σ)
  have h1 : ev aW (ren σ f) = WTheta θ (ev aW f) := by
    have e : ren σ f = ev (fun i => X (extPerm σ i)) f := rfl
    rw [e, comp_ev (ev aW), comp_ev (WTheta θ)]
    refine congrArg (fun a => ev a f) (funext fun i => ?_)
    show ev aW (X (extPerm σ i)) = WTheta θ (aW i)
    rw [ev_X]
    apply BilAlg.ext_toM
    simp [WTheta, aW, Xw, pmap, θ, pairPerm, av, bv]
  show (BilAlg.toM wm (ev aW (ren σ f))).1 = θ (BilAlg.toM wm (ev aW f)).1
  rw [h1]; rfl

lemma cB_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Pmult n) :
    cB n (permP σ f) = actF σ (cB n f) := by
  apply linT_inj n
  rw [linT_actF]
  show linT n (fun T => CI (psiB.symm ((permP σ f : Pmult n) : FA)) T.1) =
    MvPolynomial.rename _ (linT n (fun T => CI (psiB.symm (f : FA)) T.1))
  rw [← EW_linT (permP σ f).2, ← EW_linT f.2]
  exact EW_ren σ f.1

lemma cB_out {n : ℕ} (hn : 2 ≤ n) (f : Pmult n) (T : PS n)
    (hT : T.1 = ∅ ∨ T.1 = Finset.range n) : cB n f T = 0 := by
  show CI _ T.1 = 0
  have hg := isML_of_MLOn (isMLOn_of_mem f.2)
  rw [CI]; refine Finset.sum_eq_zero fun w hw => ?_
  obtain ⟨hws, hwT⟩ := Finset.mem_filter.1 hw
  have := IW_ne w (hg w hws).1 (hg w hws).2 hn
  rcases hT with h | h <;> rw [h] at hwT
  · exact absurd hwT this.1
  · exact absurd hwT this.2

/-! ### The bicommutative variety -/

/-- the T-ideal of the bicommutative variety -/
noncomputable abbrev TB : Submodule ℂ FA := Tgen bicomS

lemma TB_isT : IsTIdeal TB := Tgen_isTIdeal _

lemma bicom_iff (g : Tr →₀ ℂ) :
    psiB g ∈ TB ↔ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (μ : Mult ℂ V),
      IsDNov (0 : ℂ) μ → IsIdent μ g := by
  rw [TB, mem_Tgen_iff]
  constructor
  · intro H V _ _ μ hμ
    rw [← bil_ident]
    refine H (BilAlg μ) fun g' hg' a => ?_
    rcases hg' with rfl | rfl
    · apply (BilAlg.toM μ).injective
      have := hμ.1 (BilAlg.toM μ (a 0)) (BilAlg.toM μ (a 1)) (BilAlg.toM μ (a 2))
      simp only [zero_smul, zero_sub, neg_inj] at this
      simp [lcP', map_sub, this]
    · apply (BilAlg.toM μ).injective
      have := hμ.2 (BilAlg.toM μ (a 0)) (BilAlg.toM μ (a 1)) (BilAlg.toM μ (a 2))
      simp [S2Paper.rcP, map_sub, this]
  · intro h B _ _ _ _ hB
    rw [ring_ident]
    refine h B (LinearMap.mul ℂ B) ⟨fun x y z => ?_, fun x y z => ?_⟩
    · have := hB lcP' (by simp [bicomS]) (asg3 x y z)
      simp [lcP', asg3, sub_eq_zero] at this
      simp [this]
    · have := hB S2Paper.rcP (by simp [bicomS]) (asg3 x y z)
      simp [S2Paper.rcP, asg3, sub_eq_zero] at this
      simpa using this

lemma cB_ker {n : ℕ} (hn : 2 ≤ n) (f : Pmult n) : cB n f = 0 ↔ (f : FA) ∈ TB := by
  set g := psiB.symm (f : FA) with hgdef
  have hgf : psiB g = f := LinearEquiv.apply_symm_apply _ _
  have hg : IsML n g := isML_of_MLOn (isMLOn_of_mem f.2)
  have hV : (⊤ : Submodule ℂ (Fin 1 → ℂ)) ≠ ⊥ := top_ne_bot
  show (fun T : PS n => CI g T.1) = 0 ↔ _
  rw [← hgf, bicom_iff, ← prop_piW_variety' hV hg hn, prop_piW_A hg hn hV]
  constructor
  · intro h I hI; exact congrFun h ⟨I, Finset.mem_powerset.2 hI⟩
  · intro h; funext T; exact h T.1 (Finset.mem_powerset.1 T.2)

lemma vars_toFM : ∀ w : Tr, Tr.ML w → S2Paper.vars (toFM w) = (Tr.vars w).val
  | .leaf _, _ => rfl
  | .node u v, ⟨hu, hv, hdj⟩ => by
    show S2Paper.vars (toFM u) + S2Paper.vars (toFM v) = _
    rw [vars_toFM u hu, vars_toFM v hv, Tr.vars, ← Finset.disjUnion_eq_union _ _ hdj]; rfl

lemma psiB_mem_Pmult {n : ℕ} {g : Tr →₀ ℂ} (hg : IsML n g) : psiB g ∈ Pmult n := by
  rw [← Finsupp.sum_single g, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w hw => ?_
  rw [psiB_single]
  refine Submodule.smul_mem _ _ (mon_mem_Pmult ?_)
  show S2Paper.vars (toFM w) = Multiset.range n
  rw [vars_toFM w (hg w hw).1, (hg w hw).2, Finset.range_val]

/-- the nonempty proper subsets -/
noncomputable def SB (n : ℕ) : Finset (PS n) := Finset.univ.filter fun T => 0 < T.1.card ∧ T.1.card < n

lemma SB_inv (n : ℕ) : ∀ σ T, actPS σ T ∈ SB n ↔ T ∈ SB n := by
  intro σ T; simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and, actPS, actT_card]

/-- the coordinates of `P_n(TB)` -/
noncomputable def PsiB (n : ℕ) : Pmult n →ₗ[ℂ] (SB n → ℂ) :=
  LinearMap.funLeft ℂ ℂ (Subtype.val : SB n → PS n) ∘ₗ cB n

lemma PsiB_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : Pmult n) :
    PsiB n (permP σ f) = actS (SB n) (SB_inv n) σ (PsiB n f) := by
  ext T; simp only [PsiB, LinearMap.comp_apply, LinearMap.funLeft_apply, cB_perm]; rfl

lemma PsiB_ker {n : ℕ} (hn : 2 ≤ n) (f : Pmult n) : PsiB n f = 0 ↔ (f : FA) ∈ TB := by
  rw [← cB_ker hn]
  constructor
  · intro h; funext T
    by_cases hT : T ∈ SB n
    · exact congrFun h ⟨T, hT⟩
    · refine cB_out hn f T ?_
      simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hT
      have hle : T.1.card ≤ n := by simpa using Finset.card_le_card (Finset.mem_powerset.1 T.2)
      by_cases h0 : T.1.card = 0
      · exact Or.inl (Finset.card_eq_zero.1 h0)
      · exact Or.inr (Finset.eq_of_subset_of_card_le (Finset.mem_powerset.1 T.2)
          (by simp; exact hT (by omega)))
  · intro h; ext T; simp [PsiB, h]

lemma PsiB_surj {n : ℕ} (hn : 2 ≤ n) : Function.Surjective (PsiB n) := by
  intro ψ
  set φ : Sub n → ℂ := fun T => if h : T ∈ SB n then ψ ⟨T, h⟩ else 0
  have hφ : φ ∈ Wn (K := ℂ) n := ⟨by simp [φ, SB], by simp [φ, SB]⟩
  rw [← imageW_eq hn] at hφ
  obtain ⟨g, hg, hgφ⟩ := hφ
  refine ⟨⟨psiB g, psiB_mem_Pmult hg⟩, ?_⟩
  ext ⟨T, hT⟩
  show CI (psiB.symm (psiB g)) T.1 = ψ ⟨T, hT⟩
  rw [LinearEquiv.symm_apply_apply, ← CImap_apply, hgφ]
  simp [φ, hT]

lemma card_SB_fixed {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((SB n).filter fun T => actPS σ T = T).card = ∑ k ∈ Finset.Ico 1 n, fixK n k σ := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun T : PS n => T.1.card) (t := Finset.Ico 1 n)
    (fun T hT => by
      rw [Finset.mem_coe, Finset.mem_filter] at hT
      have h0 := hT.1
      simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and] at h0
      exact Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨h0.1, h0.2⟩))]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
  rw [fixK]
  refine Finset.card_bij (fun T _ => T.1) ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_filter] at hT
    obtain ⟨⟨_, hfix⟩, hc⟩ := hT
    exact Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.mem_powerset.1 T.2, hc⟩,
      congrArg Subtype.val hfix⟩
  · intro T _ T' _ h; exact Subtype.ext h
  · intro T hT
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.1 h1
    refine ⟨⟨T, Finset.mem_powerset.2 hs⟩, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨?_, Subtype.ext h2⟩, hc⟩
    simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- **`cor:pibicom`**, the cocharacter of the bicommutative variety: for `n ≥ 2`,
`χ_n = ∑_{k=1}^{n−1} χ_{M_k}` -/
theorem cochar_bicom {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    cochar TB TB_isT n σ = ∑ k ∈ Finset.Ico 1 n, (fixK n k σ : ℂ) := by
  rw [cochar_eq_card TB TB_isT (SB n) (SB_inv n) (PsiB n) (PsiB_surj hn) (PsiB_ker hn) (PsiB_perm n),
    card_SB_fixed]
  push_cast; rfl

/-- **`cor:pibicom`**: the varieties of anti-Novikov and of bicommutative algebras have the same
cocharacters -/
theorem cor_pibicom_cochar {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    cochar TB TB_isT n σ = cochar TAN (Tgen_isTIdeal _) n σ := by
  have e : ∑ k ∈ Finset.range n, (fixK n k σ : ℂ) = (fixK n 0 σ : ℂ) + ∑ k ∈ Finset.Ico 1 n, (fixK n k σ : ℂ) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rw [cochar_bicom hn, cochar_AN hn, e, fixK_zero]
  push_cast; ring

/-- **`cor:pibicom`**, the decomposition (Young's rule `hY` is a cited hypothesis):
`χ_n(bicommutative) = (n−1)χ_{(n)} + ∑_{j=1}^{⌊n/2⌋}(n−2j+1)χ_{(n−j,j)}` -/
theorem cor_pibicom_young {n : ℕ} (hn : 2 ≤ n) (χ : ℕ → Equiv.Perm (Fin n) → ℂ)
    (hY : ∀ k ≤ n, ∀ σ, (fixK n k σ : ℂ) = ∑ j ∈ Finset.range (min k (n - k) + 1), χ j σ)
    (σ : Equiv.Perm (Fin n)) :
    cochar TB TB_isT n σ =
      (n - 1 : ℂ) * χ 0 σ + ∑ j ∈ Finset.Icc 1 (n / 2), ((n : ℂ) - 2 * j + 1) * χ j σ := by
  rw [cor_pibicom_cochar hn]; exact cochar_young hn χ hY σ

end DNov
