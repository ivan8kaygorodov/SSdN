import DNov.PIchain

/-!
# §7: Corollary `cor:pibicom` (codimensions)

`c_n(𝐖_r(𝐕)) = 2^n − 2 = c_n(𝐒₂)` for `𝐕 ≠ 0`; with the cited results ([ks26, Theorem 6],
[dit11]) these are the codimensions of the anti-Novikov and of the bicommutative variety.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Tr Classical Module

universe u

variable {K : Type u} [Field K] {n : ℕ}

/-- `f ↦ (C_I(f))_I` -/
noncomputable def CImap (n : ℕ) : (Tr →₀ K) →ₗ[K] (Sub n → K) :=
  LinearMap.pi fun I => Finsupp.linearCombination K (fun w => if IW w = I.1 then (1 : K) else 0)

lemma CImap_apply (f : Tr →₀ K) (I : Sub n) : CImap n f I = CI f I.1 := by
  simp [CImap, CI, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_filter]

lemma CImap_single (w : Tr) (I : Sub n) :
    CImap (K := K) n (Finsupp.single w 1) I = if IW w = I.1 then 1 else 0 := by simp [CImap]

/-- `{ψ : ψ(∅) = 0, ψ([n]) = 0}` -/
noncomputable def Wn (n : ℕ) : Submodule K (Sub n → K) where
  carrier := {ψ | ψ ⟨∅, Finset.empty_mem_powerset _⟩ = 0 ∧
    ψ ⟨Finset.range n, Finset.mem_powerset_self _⟩ = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c a ha := ⟨by simp [ha.1], by simp [ha.2]⟩

lemma IW_ne (w : Tr) (hw : ML w) (hv : vars w = Finset.range n) (hn : 2 ≤ n) :
    IW w ≠ ∅ ∧ IW w ≠ Finset.range n := by
  obtain ⟨u, v, rfl⟩ := node_of_ML hn hv
  constructor
  · intro h
    have : hd (node u v) ∈ IW (node u v) := Finset.mem_filter.2 ⟨hd_mem _, mm_hd_node u v⟩
    rw [h] at this; simp at this
  · intro h
    have e := sum_mm _ hw
    have hge : ∀ k ∈ Finset.range n, 1 ≤ Tr.mm (node u v) k := by
      intro k hk; rw [← h] at hk; exact (Finset.mem_filter.1 hk).2
    have h3 := Finset.card_nsmul_le_sum (Finset.range n) (fun k => Tr.mm (node u v) k) 1 hge
    rw [Finset.card_range, smul_eq_mul, mul_one] at h3
    rw [hv, Finset.card_range] at e
    omega

lemma mapW_le (hn : 2 ≤ n) : Submodule.map (CImap (K := K) n) (Pn n) ≤ Wn n := by
  rintro _ ⟨f, hf, rfl⟩
  rw [← Finsupp.sum_single f, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w hw => ?_
  rw [show Finsupp.single w (f w) = f w • Finsupp.single w 1 by simp, map_smul]
  refine Submodule.smul_mem _ _ ⟨?_, ?_⟩
  · rw [CImap_single, if_neg]; exact (IW_ne w (hf w hw).1 (hf w hw).2 hn).1
  · rw [CImap_single, if_neg]; exact (IW_ne w (hf w hw).1 (hf w hw).2 hn).2

/-- `I(w)` for the monomial of `prop:ks` (B) -/
lemma IW_ksMon {S : Finset ℕ} (hS : S ⊆ Finset.range n) (h1 : S.Nonempty)
    (h2 : (Finset.range n \ S).Nonempty) : IW (wS (n := n) S h1 h2) = S := by
  have hnd := wS_nodup hS h1 h2
  ext k
  simp only [IW, Finset.mem_filter, wS_vars hS h1 h2]
  by_cases hk : k = S.min' h1
  · subst hk
    have hm : 1 ≤ Tr.mm (node (Tr.leaf (S.min' h1)) (rn ((S.erase (S.min' h1)).sort (· ≤ ·))
        ((Finset.range n \ S).min' h2))) (S.min' h1) :=
      mm_hd_node (Tr.leaf (S.min' h1)) _
    have hdisj : Disjoint (vars (node (Tr.leaf (S.min' h1)) (rn ((S.erase (S.min' h1)).sort (· ≤ ·))
        ((Finset.range n \ S).min' h2))))
        (((Finset.range n \ S).erase ((Finset.range n \ S).min' h2)).sort (· ≤ ·)).toFinset := by
      obtain ⟨-, -, -, h4, h5⟩ := ksMon_nodup_parts hnd
      rw [vars, vars, vars_rn, Finset.disjoint_union_left]
      exact ⟨by simpa using h4, by simpa [List.toFinset_cons] using h5⟩
    have hmm := mm_ln _ _ hdisj (ksMon_nodup_parts hnd).2.1 (S.min' h1)
    constructor
    · intro _; exact S.min'_mem h1
    · intro _
      refine ⟨Finset.mem_range.2 (Finset.mem_range.1 (hS (S.min'_mem h1))), ?_⟩
      rw [wS, ksMon, hmm]; omega
  · rw [show Tr.mm (wS (n := n) S h1 h2) k = _ from ksMon_mm hnd k hk]
    simp only [Finset.mem_sort, Finset.mem_erase]
    constructor
    · rintro ⟨-, h⟩; split_ifs at h with h'; exact h'.2; omega
    · intro hkS; exact ⟨Finset.mem_range.2 (Finset.mem_range.1 (hS hkS)), by rw [if_pos ⟨hk, hkS⟩]⟩

theorem imageW_eq (hn : 2 ≤ n) : Submodule.map (CImap (K := K) n) (Pn n) = Wn n := by
  refine le_antisymm (mapW_le hn) fun ψ hψ => ?_
  set M := Submodule.map (CImap (K := K) n) (Pn n)
  have hdecomp : ψ = ∑ I : Sub n, ψ I • Pi.single I (1 : K) := by
    funext J; simp [Finset.sum_apply, Pi.single_apply]
  rw [hdecomp]
  refine M.sum_mem fun I _ => ?_
  by_cases h1 : I.1.Nonempty
  · by_cases h2 : (Finset.range n \ I.1).Nonempty
    · refine M.smul_mem _ ⟨Finsupp.single (wS I.1 h1 h2) 1, fun w hw => ?_, ?_⟩
      · rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hw
        subst hw
        exact ⟨ksMon_ML (wS_nodup (Finset.mem_powerset.1 I.2) h1 h2),
          wS_vars (Finset.mem_powerset.1 I.2) h1 h2⟩
      · funext J
        rw [CImap_single, IW_ksMon (Finset.mem_powerset.1 I.2) h1 h2, Pi.single_apply]
        by_cases hJ : J = I
        · subst hJ; simp
        · rw [if_neg hJ, if_neg (fun e => hJ (Subtype.ext e.symm))]
    · have : I = ⟨Finset.range n, Finset.mem_powerset_self _⟩ := Subtype.ext
        (Finset.Subset.antisymm (Finset.mem_powerset.1 I.2) (Finset.sdiff_eq_empty_iff_subset.1
          (Finset.not_nonempty_iff_eq_empty.1 h2)))
      rw [this, hψ.2, zero_smul]; exact M.zero_mem
  · have : I = ⟨∅, Finset.empty_mem_powerset _⟩ :=
      Subtype.ext (Finset.not_nonempty_iff_eq_empty.1 h1)
    rw [this, hψ.1, zero_smul]; exact M.zero_mem

lemma finrank_Wn (hn : 1 ≤ n) : finrank K (Wn (K := K) n) = 2 ^ n - 2 := by
  let top : Sub n := ⟨Finset.range n, Finset.mem_powerset_self _⟩
  let emp : Sub n := ⟨∅, Finset.empty_mem_powerset _⟩
  have hte : top ≠ emp := fun h => by
    have := congrArg (fun T : Sub n => T.1.card) h; simp [top, emp] at this; omega
  let Lf : (Sub n → K) →ₗ[K] K × K := LinearMap.prod (LinearMap.proj emp) (LinearMap.proj top)
  have hker : LinearMap.ker Lf = Wn n := by
    ext φ; rw [LinearMap.mem_ker]
    show (φ emp, φ top) = 0 ↔ _
    rw [Prod.mk_eq_zero]; exact Iff.rfl
  have hsurj : Function.Surjective Lf := by
    rintro ⟨a, b⟩
    refine ⟨(Pi.single emp a + Pi.single top b : Sub n → K), ?_⟩
    show ((Pi.single emp a + Pi.single top b : Sub n → K) emp,
      (Pi.single emp a + Pi.single top b : Sub n → K) top) = (a, b)
    simp [Pi.single_apply, hte, hte.symm]
  have := LinearMap.finrank_range_add_finrank_ker Lf
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, hker, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_powerset,
    Finset.card_range] at this
  omega

/-- `c_n(𝐖_r(𝐕)) = 2^n − 2` for `𝐕 ≠ 0` -/
theorem codim_W {r : ℕ} {Vs : Submodule K (Fin r → K)} (hV : Vs ≠ ⊥) (hn : 2 ≤ n) :
    codimN (WAlg r Vs) n = 2 ^ n - 2 := by
  unfold codimN
  rw [finrank_map_eq_of_ker (Pn n) (evMap (WAlg r Vs)) (CImap (K := K) n), imageW_eq hn,
    finrank_Wn (by omega)]
  intro f hf
  rw [evMap_zero, prop_piW_A hf hn hV]
  constructor
  · intro h; funext I; simp [CImap_apply, h I.1 (Finset.mem_powerset.1 I.2)]
  · intro h I hI
    have := congrFun h ⟨I, Finset.mem_powerset.2 hI⟩
    simpa [CImap_apply] using this

/-- **Corollary `cor:pibicom`** (codimensions): `c_n(𝐒₂) = c_n(𝐖_r(𝐕)) = 2^n − 2` (`𝐕 ≠ 0`); by
[ks26, Theorem 6] and [dit11] (`prop_piNF_B_variety`, `prop_piW_variety`) these are the
codimensions of the varieties of anti-Novikov and of bicommutative algebras -/
theorem cor_pibicom_codim [CharZero K] {r : ℕ} {Vs : Submodule K (Fin r → K)} (hV : Vs ≠ ⊥)
    (hn : 2 ≤ n) : codimN (S2 (K := K)) n = codimN (WAlg r Vs) n := by
  rw [codim_W hV hn]
  unfold codimN
  rw [finrank_map_eq_of_ker (Pn n) (evMap (S2 (K := K))) (evMap (NF (K := K) K 1)) (fun f hf => by
    rw [evMap_zero, evMap_zero]; exact ident_iso S2iso f)]
  exact codim_NF_nonnil hn (fun e => by simp)

end DNov
