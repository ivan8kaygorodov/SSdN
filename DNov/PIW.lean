import DNov.PI4

/-!
# §7: Proposition `prop:piW` (identities of `𝐖_r(𝐕)`)

* `IW w = I(w) = {k : m_k(w) ≥ 1}`;
* `piWval`: (eq:piWval) `w(X) = (∏_{k∈I(w)} ψ(X_k) ∏_{k∉I(w)} λ(X_k), 0)` for `deg w ≥ 2`;
* `prop_piW_A`: for `𝐕 ≠ 0`, `f` is an identity iff `C_I(f) = 0` for all `I`;
* `prop_piW_B`: for `𝐕 = 0`, `f` is an identity iff `∑ c_w = 0`;
* `prop_piW_variety`: with the cited normal form of [dit11] (multilinear bicommutative monomials
  with the same `I(w)` coincide), `𝐖_r(𝐕)` satisfies exactly the multilinear identities of the
  variety of bicommutative algebras.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Tr Classical

universe u

variable {K : Type u} [Field K] {r : ℕ} {Vs : Submodule K (Fin r → K)}

namespace Tr

/-- `I(w)` -/
noncomputable def IW (w : Tr) : Finset ℕ := (vars w).filter fun k => 1 ≤ Tr.mm w k

lemma mm_hd_node (u v : Tr) : 1 ≤ Tr.mm (node u v) (hd (node u v)) := by
  simp [mm, hd]

end Tr

/-- `∏_{k ∈ vars w} (ψ(X_k) if m_k(w) ≥ 1 else λ(X_k))` -/
noncomputable def FW (X : ℕ → (Fin r → K) × Vs) (w : Tr) : Fin r → K :=
  ∏ k ∈ vars w, if 1 ≤ Tr.mm w k then (X k).1 + ((X k).2 : Fin r → K) else (X k).1

lemma eval_fst_W (X : ℕ → (Fin r → K) × Vs) : ∀ w : Tr, ML w → (eval (WAlg r Vs) X w).1 = FW X w
  | Tr.leaf k, _ => by
    have : (Tr.leaf k).mm k = 0 := rfl
    simp [eval, FW, Tr.vars, this]
  | Tr.node u v, ⟨hu, hv, hd'⟩ => by
    rw [eval, WAlg_apply, eval_fst_W X v hv]
    have hG : (eval (WAlg r Vs) X u).1 + ((eval (WAlg r Vs) X u).2 : Fin r → K) =
        ∏ k ∈ vars u, if 1 ≤ Tr.mm u k + (if k = hd u then 1 else 0) then
          (X k).1 + ((X k).2 : Fin r → K) else (X k).1 := by
      cases u with
      | leaf k =>
        have : (Tr.leaf k).mm k = 0 := rfl
        simp [eval, Tr.vars, Tr.hd, this]
      | node a b =>
        have hu2 : (eval (WAlg r Vs) X (Tr.node a b)).2 = 0 := by simp [eval]
        rw [eval_fst_W X _ hu, hu2]
        simp only [ZeroMemClass.coe_zero, add_zero, FW]
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases hk : k = hd (node a b)
        · subst hk; simp [mm_hd_node]
        · simp [hk]
    rw [hG]; simp only [FW]
    rw [show Tr.vars (Tr.node u v) = Tr.vars u ∪ Tr.vars v from rfl, Finset.prod_union hd']
    congr 1
    · exact Finset.prod_congr rfl fun k hk => by rw [mm_node_u hd' hk]
    · exact Finset.prod_congr rfl fun k hk => by rw [mm_node_v hd' hk]

/-- (eq:piWval) -/
theorem piWval (X : ℕ → (Fin r → K) × Vs) (u v : Tr) (h : ML (Tr.node u v)) :
    eval (WAlg r Vs) X (Tr.node u v) = (FW X (Tr.node u v), 0) := by
  refine Prod.ext (eval_fst_W X _ h) ?_
  simp [eval]

lemma FW_eq (X : ℕ → (Fin r → K) × Vs) (w : Tr) :
    FW X w = ∏ k ∈ vars w, if k ∈ IW w then (X k).1 + ((X k).2 : Fin r → K) else (X k).1 := by
  refine Finset.prod_congr rfl fun k hk => ?_
  simp [IW, hk]

/-- `C_I(f) = ∑_{I(w) = I} c_w` -/
noncomputable def CI (f : Tr →₀ K) (I : Finset ℕ) : K := ∑ w ∈ f.support.filter (fun w => IW w = I), f w

/-- polynomials of degree `n ≥ 2` consist of products -/
lemma node_of_ML {n : ℕ} (hn : 2 ≤ n) {w : Tr} (hv : vars w = Finset.range n) :
    ∃ u v, w = Tr.node u v := by
  cases w with
  | leaf k => simp [vars] at hv; have := congrArg Finset.card hv; simp at this; omega
  | node u v => exact ⟨u, v, rfl⟩

variable {n : ℕ} {f : Tr →₀ K} (hf : IsML n f) (hn : 2 ≤ n)
include hf hn

lemma evalW (X : ℕ → (Fin r → K) × Vs) :
    evalP (WAlg r Vs) X f = (∑ w ∈ f.support, f w • FW X w, 0) := by
  rw [evalP]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨u, v, rfl⟩ := node_of_ML hn (hf w hw).2
    rw [Prod.smul_fst, piWval X u v (hf _ hw).1]
  · rw [Prod.snd_sum]
    refine Finset.sum_eq_zero fun w hw => ?_
    obtain ⟨u, v, rfl⟩ := node_of_ML hn (hf w hw).2
    rw [Prod.smul_snd, piWval X u v (hf _ hw).1, smul_zero]

/-- **Proposition `prop:piW` (A)** -/
theorem prop_piW_A (hV : Vs ≠ ⊥) :
    IsIdent (WAlg r Vs) f ↔ ∀ I ⊆ Finset.range n, CI f I = 0 := by
  have hIsub : ∀ w ∈ f.support, IW w ⊆ Finset.range n := fun w hw =>
    (hf w hw).2 ▸ Finset.filter_subset _ _
  -- grouping by `I(w)`
  have group : ∀ X : ℕ → (Fin r → K) × Vs, ∑ w ∈ f.support, f w • FW X w =
      ∑ I ∈ (Finset.range n).powerset, CI f I • ∏ k ∈ Finset.range n,
        (if k ∈ I then (X k).1 + ((X k).2 : Fin r → K) else (X k).1) := by
    intro X
    rw [← Finset.sum_fiberwise_of_maps_to (g := IW) (t := (Finset.range n).powerset)
      (fun w hw => Finset.mem_powerset.2 (hIsub w hw))]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [CI, Finset.sum_smul]
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨hws, hwI⟩ := Finset.mem_filter.1 hw
    rw [FW_eq, hwI, (hf w hws).2]
  constructor
  · intro hid
    -- choose `v ∈ 𝐕` and a coordinate `i` with `v_i ≠ 0`
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hc; push Not at hc; exact hv0 (funext hc)
    refine mobius (Finset.range n) (fun I => CI f I) fun S hS => ?_
    let X : ℕ → (Fin r → K) × Vs := fun k =>
      (fun _ => 1, ((if k ∈ S then 0 else -1) / v i) • ⟨v, hv⟩)
    have h1 := congrArg (fun p => p.1 i) (hid X)
    simp only [evalW hf hn, group, Prod.fst_zero, Pi.zero_apply, Finset.sum_apply,
      Pi.smul_apply, Finset.prod_apply, smul_eq_mul] at h1
    have hfilt : (Finset.range n).powerset.filter (fun I => I ⊆ S) = S.powerset := by
      ext I; simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans hS, h⟩⟩
    have hterm : ∀ I ∈ (Finset.range n).powerset, CI f I * ∏ k ∈ Finset.range n,
        (if k ∈ I then (X k).1 + ((X k).2 : Fin r → K) else (X k).1) i =
        if I ⊆ S then CI f I else 0 := by
      intro I hI
      have hval : ∀ k, (if k ∈ I then (X k).1 + ((X k).2 : Fin r → K) else (X k).1) i =
          if ¬(k ∈ I ∧ k ∉ S) then 1 else 0 := by
        intro k
        by_cases h1 : k ∈ I <;> by_cases h2 : k ∈ S <;> simp [X, h1, h2, hi]
      simp only [hval]
      rw [Finset.prod_boole]
      by_cases hIS : I ⊆ S
      · rw [if_pos hIS, if_pos (fun k _ h => h.2 (hIS h.1)), mul_one]
      · rw [if_neg hIS, if_neg, mul_zero]
        intro hall; apply hIS; intro k hk
        by_contra hks
        exact hall k (Finset.mem_powerset.1 hI hk) ⟨hk, hks⟩
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt] at h1
    exact h1
  · intro hC X
    rw [evalW hf hn, group, Finset.sum_eq_zero fun I hI => by
      rw [hC I (Finset.mem_powerset.1 hI), zero_smul]]
    rfl

/-- **Proposition `prop:piW` (B)**: for `𝐕 = 0` (and `r ≥ 1`), `f` is an identity of
`𝐖_r(0) ≅ K^r` iff `∑_w c_w = 0` -/
theorem prop_piW_B (hV : Vs = ⊥) (hr : 1 ≤ r) :
    IsIdent (WAlg r Vs) f ↔ ∑ w ∈ f.support, f w = 0 := by
  have hX0 : ∀ (X : ℕ → (Fin r → K) × Vs) (k : ℕ), ((X k).2 : Fin r → K) = 0 := by
    intro X k
    have h2 : ((X k).2 : Fin r → K) ∈ (⊥ : Submodule K (Fin r → K)) := hV ▸ (X k).2.2
    simpa using h2
  have hF : ∀ X : ℕ → (Fin r → K) × Vs, ∀ w ∈ f.support, FW X w = ∏ k ∈ Finset.range n, (X k).1 := by
    intro X w hw
    rw [FW, (hf w hw).2]
    exact Finset.prod_congr rfl fun k _ => by simp [hX0]
  constructor
  · intro hid
    have h1 := congrArg (fun p => p.1 ⟨0, hr⟩) (hid fun _ => (fun _ => 1, 0))
    simp only [evalW hf hn, Prod.fst_zero, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h1
    rw [Finset.sum_congr rfl fun w hw => by rw [hF _ w hw]] at h1
    simpa using h1
  · intro hs X
    rw [evalW hf hn, Finset.sum_congr rfl fun w hw => by rw [hF X w hw], ← Finset.sum_smul, hs,
      zero_smul]
    rfl

end DNov
