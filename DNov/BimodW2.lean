import DNov.BimodW

/-!
# §6.2: Proposition `prop:bimodW` (A)
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} {Vs : Submodule K (Fin n → K)}
  {M : Type*} [AddCommGroup M] [Module K M]
  {ℓ ρ : ((Fin n → K) × Vs) →ₗ[K] End K M}

omit [IsAlgClosed K] in
/-- the coefficient of an operator on a one-dimensional space, as a linear functional -/
lemma scalar_coeff (h1 : finrank K M = 1) : ∃ c : End K M →ₗ[K] K, ∀ T, T = c T • 1 := by
  haveI := Module.finite_of_finrank_eq_succ h1
  let e : M ≃ₗ[K] K :=
    ((finBasisOfFinrankEq K M h1).equivFun).trans (LinearEquiv.funUnique (Fin 1) K K)
  have hu : ∀ u : M, u = e u • e.symm 1 := fun u => by
    rw [← LinearEquiv.map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  refine ⟨e.toLinearMap.comp (LinearMap.applyₗ (e.symm 1)), fun T => LinearMap.ext fun u => ?_⟩
  simp only [LinearMap.smul_apply, Module.End.one_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearMap.applyₗ_apply_apply]
  conv_lhs => rw [hu u, map_smul]
  conv_rhs => rw [hu u]
  rw [smul_comm]
  congr 1
  conv_lhs => rw [hu (T (e.symm 1))]

omit [IsAlgClosed K] in
/-- an irreducible bimodule all of whose subspaces are invariant is one-dimensional -/
lemma one_dim_of_all_inv {A : Type*} [AddCommGroup A] [Module K A] {ℓ ρ : A →ₗ[K] End K M}
    (hirr : IsIrredBimod ℓ ρ) (hall : ∀ N, IsInv ℓ ρ N) : finrank K M = 1 := by
  obtain ⟨m, -, hm⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hirr.1
  rcases hirr.2 (K ∙ m) (hall _) with h0 | h0
  · exact absurd h0 (by simpa using hm)
  · rw [← finrank_top, ← h0, finrank_span_singleton hm]

section

variable (h : IsBimod (0 : K) (WAlg n Vs) ℓ ρ)
include h

omit [IsAlgClosed K] in
lemma decL (x : (Fin n → K) × Vs) :
    ℓ x = ∑ j, x.1 j • ℓ (fW j) + ℓ (LinearMap.inr K _ _ x.2) := by
  conv_lhs => rw [W_decomp x]
  simp [map_sum]
omit [IsAlgClosed K] in
lemma decR (x : (Fin n → K) × Vs) :
    ρ x = ∑ j, x.1 j • ρ (fW j) + ρ (LinearMap.inr K _ _ x.2) := by
  conv_lhs => rw [W_decomp x]
  simp [map_sum]

omit [IsAlgClosed K] in
/-- invariance under the generators `f_j`, `u ∈ 𝐕` suffices -/
lemma inv_of_gen {N : Submodule K M}
    (hL : ∀ j, ∀ u ∈ N, ℓ (fW j) u ∈ N) (hR : ∀ j, ∀ u ∈ N, ρ (fW j) u ∈ N)
    (hLu : ∀ v, ∀ u ∈ N, ℓ (LinearMap.inr K _ _ v) u ∈ N)
    (hRu : ∀ v, ∀ u ∈ N, ρ (LinearMap.inr K _ _ v) u ∈ N) : IsInv ℓ ρ N := by
  intro x u hu
  rw [decL h x, decR h x]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  exact ⟨N.add_mem (N.sum_mem fun j _ => N.smul_mem _ (hL j u hu)) (hLu _ u hu),
    N.add_mem (N.sum_mem fun j _ => N.smul_mem _ (hR j u hu)) (hRu _ u hu)⟩

omit [IsAlgClosed K] in
lemma a1 (v : Vs) (i : Fin n) :
    (v : Fin n → K) i • ℓ (fW i) = ρ (fW i) * ℓ (LinearMap.inr K _ _ v) := by
  rw [← bmL h, show LinearMap.inr K (Fin n → K) Vs v = (0, v) from rfl, W_uf, map_smul]
omit [IsAlgClosed K] in
lemma a2 (v : Vs) (i : Fin n) : ρ (LinearMap.inr K _ _ v) * ℓ (fW i) = 0 := by
  rw [← bmL h, show LinearMap.inr K (Fin n → K) Vs v = (0, v) from rfl, W_fu, map_zero]
omit [IsAlgClosed K] in
lemma a3 (v w : Vs) : ρ (LinearMap.inr K _ _ w) * ℓ (LinearMap.inr K _ _ v) = 0 := by
  rw [← bmL h, show LinearMap.inr K (Fin n → K) Vs v = (0, v) from rfl,
    show LinearMap.inr K (Fin n → K) Vs w = (0, w) from rfl, W_uu, map_zero]
omit [IsAlgClosed K] in
lemma LjLi {i j : Fin n} (hij : i ≠ j) : ℓ (fW j) * ℓ (fW i) = 0 := by
  rw [LiRi h i, ← mul_assoc, LjRi h hij, zero_mul]

/-- an irreducible bimodule on which only commuting operators `σ(u)`, `u ∈ 𝐕`, matter -/
lemma one_dim_V (hirr : IsIrredBimod ℓ ρ) (σ : ((Fin n → K) × Vs) →ₗ[K] End K M)
    (hcomm : ∀ v w, σ (LinearMap.inr K _ _ v) * σ (LinearMap.inr K _ _ w) =
      σ (LinearMap.inr K _ _ w) * σ (LinearMap.inr K _ _ v))
    (hgen : ∀ N : Submodule K M, (∀ v, ∀ u ∈ N, σ (LinearMap.inr K _ _ v) u ∈ N) → IsInv ℓ ρ N) :
    finrank K M = 1 := by
  let b := Module.finBasis K Vs
  let T : Fin (finrank K Vs) → End K M := fun k => σ (LinearMap.inr K _ _ (b k))
  refine irred_comm_one_dim T (fun i j => hcomm _ _) hirr.1 fun N hN => hirr.2 N (hgen N ?_)
  intro v u hu
  rw [← b.sum_repr v, map_sum, map_sum]
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact N.sum_mem fun k _ => N.smul_mem _ (hN k u hu)

/-- **Proposition `prop:bimodW` (A)**: every irreducible bicommutative bimodule over `𝐖_r(𝐕)` is
one-dimensional and isomorphic to `𝓜_i`, `𝓜^ℓ_μ` or `𝓜^r_ν` (`ν ≠ 0`) -/
theorem prop_bimodW_A (hirr : IsIrredBimod ℓ ρ) :
    finrank K M = 1 ∧
      ((∃ i, ∀ x, ℓ x = (x.1 i + (x.2 : Fin n → K) i) • 1 ∧ ρ x = x.1 i • 1) ∨
       (∃ μ : Vs →ₗ[K] K, ∀ x, ℓ x = μ x.2 • 1 ∧ ρ x = 0) ∨
       (∃ ν : Vs →ₗ[K] K, ν ≠ 0 ∧ ∀ x, ℓ x = 0 ∧ ρ x = ν x.2 • 1)) := by
  -- the subspaces `L_i(𝓜)` are sub-bimodules
  have hinvL : ∀ i, IsInv ℓ ρ (LinearMap.range (ℓ (fW i))) := by
    intro i
    refine inv_of_gen h (fun j u hu => ?_) (fun j u hu => ?_) (fun v u hu => ?_) (fun v u hu => ?_)
    · obtain ⟨m, rfl⟩ := hu
      by_cases hij : i = j
      · subst hij; exact ⟨_, rfl⟩
      · rw [← mul_apply_eq_comp, LjLi h hij]; exact Submodule.zero_mem _
    · obtain ⟨m, rfl⟩ := hu
      by_cases hij : i = j
      · subst hij; rw [← mul_apply_eq_comp, ← LiRi h]; exact ⟨_, rfl⟩
      · rw [← mul_apply_eq_comp, RjLi h hij]; exact Submodule.zero_mem _
    · obtain ⟨m, rfl⟩ := hu
      rw [← mul_apply_eq_comp, (bimod_bm h _ _).2.1, mul_apply_eq_comp]; exact ⟨_, rfl⟩
    · obtain ⟨m, rfl⟩ := hu
      rw [← mul_apply_eq_comp, a2 h]; exact Submodule.zero_mem _
  by_cases hex : ∃ i, LinearMap.range (ℓ (fW i)) = ⊤
  · -- the case `𝓜 ≅ 𝓜_i`
    obtain ⟨i, hi⟩ := hex
    have hL1 : ℓ (fW i) = 1 := by
      ext m
      obtain ⟨m', rfl⟩ := (hi ▸ Submodule.mem_top : m ∈ LinearMap.range (ℓ (fW i)))
      have := pt (Li_idem h i) m'; simpa using this
    have hR1 : ρ (fW i) = 1 := by
      have := RiLi h i; rw [hL1, one_mul] at this
      have h2 := LiRi h i; rw [hL1, mul_one] at h2; exact h2.symm
    have hLj : ∀ j, j ≠ i → ℓ (fW j) = 0 := fun j hj => by
      have := LjLi h (Ne.symm hj); rwa [hL1, mul_one] at this
    have hRj : ∀ j, j ≠ i → ρ (fW j) = 0 := fun j hj => by
      have := RjLi h (Ne.symm hj); rwa [hL1, mul_one] at this
    have hRu : ∀ v, ρ (LinearMap.inr K _ _ v) = 0 := fun v => by
      have := a2 h v i; rwa [hL1, mul_one] at this
    have hLu : ∀ v, ℓ (LinearMap.inr K _ _ v) = (v : Fin n → K) i • 1 := fun v => by
      have := a1 h v i; rw [hL1, hR1, one_mul] at this; exact this.symm
    have hl : ∀ x : (Fin n → K) × Vs, ℓ x = (x.1 i + (x.2 : Fin n → K) i) • 1 := by
      intro x
      rw [decL h x, hLu, Finset.sum_eq_single i (fun j _ hj => by rw [hLj j hj, smul_zero])
        (by simp), hL1, add_smul]
    have hr : ∀ x : (Fin n → K) × Vs, ρ x = x.1 i • 1 := by
      intro x
      rw [decR h x, hRu, add_zero, Finset.sum_eq_single i (fun j _ hj => by rw [hRj j hj, smul_zero])
        (by simp), hR1]
    refine ⟨one_dim_of_all_inv hirr fun N x u hu => ?_, Or.inl ⟨i, fun x => ⟨hl x, hr x⟩⟩⟩
    rw [hl, hr]; exact ⟨N.smul_mem _ hu, N.smul_mem _ hu⟩
  · -- the case `L_i = 0` for all `i`
    push Not at hex
    have hL0 : ∀ j, ℓ (fW j) = 0 := fun j => by
      rcases hirr.2 _ (hinvL j) with h0 | h0
      · ext m; have : ℓ (fW j) m ∈ LinearMap.range (ℓ (fW j)) := ⟨m, rfl⟩
        rw [h0, Submodule.mem_bot] at this; simpa using this
      · exact absurd h0 (hex j)
    have hR0 : ∀ j, ρ (fW j) = 0 := fun j => by rw [RiLi h j, hL0, zero_mul]
    let N := ⨆ v : Vs, LinearMap.range (ℓ (LinearMap.inr K _ _ v))
    have hNinv : IsInv ℓ ρ N := by
      have key : ∀ (T : End K M), (∀ v : Vs, T * ℓ (LinearMap.inr K _ _ v) =
          ℓ (LinearMap.inr K _ _ v) * T ∨ T * ℓ (LinearMap.inr K _ _ v) = 0) → ∀ u ∈ N, T u ∈ N := by
        intro T hT u hu
        refine Submodule.iSup_induction _ (motive := fun u => T u ∈ N) hu ?_ (by simp) ?_
        · intro v u hu
          obtain ⟨m, rfl⟩ := hu
          rcases hT v with e | e
          · rw [← mul_apply_eq_comp, e, mul_apply_eq_comp]
            exact Submodule.mem_iSup_of_mem v ⟨_, rfl⟩
          · rw [← mul_apply_eq_comp, e]; exact N.zero_mem
        · intro a b ha hb; rw [map_add]; exact N.add_mem ha hb
      refine inv_of_gen h (fun j u _ => by rw [hL0]; exact N.zero_mem)
        (fun j u _ => by rw [hR0]; exact N.zero_mem) (fun w => key _ fun v => Or.inl ?_)
        (fun w => key _ fun v => Or.inr (a3 h v w))
      exact (bimod_bm h _ _).2.1
    rcases hirr.2 N hNinv with h0 | h0
    · -- `ℓ = 0`
      have hLu : ∀ v, ℓ (LinearMap.inr K _ _ v) = 0 := fun v => by
        ext m
        have : ℓ (LinearMap.inr K _ _ v) m ∈ N := Submodule.mem_iSup_of_mem v ⟨m, rfl⟩
        rw [h0, Submodule.mem_bot] at this; simpa using this
      have hl : ℓ = 0 := LinearMap.ext fun x => by
        rw [decL h x, hLu]; simp [hL0]
      have h1 := one_dim_V h hirr ρ (fun v w => (bimod_bm h _ _).1) fun N hN =>
        inv_of_gen h (fun j u _ => by rw [hL0]; exact N.zero_mem)
          (fun j u _ => by rw [hR0]; exact N.zero_mem) (fun v u _ => by rw [hLu]; exact N.zero_mem) hN
      obtain ⟨c, hc⟩ := scalar_coeff h1
      let ν : Vs →ₗ[K] K := c.comp (ρ.comp (LinearMap.inr K _ _))
      have hr : ∀ x : (Fin n → K) × Vs, ρ x = ν x.2 • 1 := by
        intro x; rw [decR h x]; simp only [hR0, smul_zero, Finset.sum_const_zero, zero_add]
        exact hc _
      refine ⟨h1, ?_⟩
      by_cases hν : ν = 0
      · right; left
        exact ⟨0, fun x => ⟨by simp [hl], by rw [hr, hν]; simp⟩⟩
      · right; right
        exact ⟨ν, hν, fun x => ⟨by simp [hl], hr x⟩⟩
    · -- `r = 0`
      have hRu : ∀ w, ρ (LinearMap.inr K _ _ w) = 0 := fun w => by
        ext m
        have hm : m ∈ N := h0 ▸ Submodule.mem_top
        refine Submodule.iSup_induction _ (motive := fun u => ρ (LinearMap.inr K _ _ w) u = 0) hm ?_
          (by simp) ?_
        · intro v u hu
          obtain ⟨m', rfl⟩ := hu
          have := pt (a3 h v w) m'; simpa using this
        · intro a b ha hb; simp only [map_add] at ha hb ⊢; rw [ha, hb, add_zero]
      have hr : ρ = 0 := LinearMap.ext fun x => by
        rw [decR h x, hRu]; simp [hR0]
      have h1 := one_dim_V h hirr ℓ (fun v w => (bimod_bm h _ _).2.1) fun N hN =>
        inv_of_gen h (fun j u _ => by rw [hL0]; exact N.zero_mem)
          (fun j u _ => by rw [hR0]; exact N.zero_mem) hN (fun v u _ => by rw [hRu]; exact N.zero_mem)
      obtain ⟨c, hc⟩ := scalar_coeff h1
      let μ : Vs →ₗ[K] K := c.comp (ℓ.comp (LinearMap.inr K _ _))
      refine ⟨h1, Or.inr (Or.inl ⟨μ, fun x => ⟨?_, by simp [hr]⟩⟩)⟩
      rw [decL h x]; simp only [hL0, smul_zero, Finset.sum_const_zero, zero_add]
      exact hc _

end

end DNov
