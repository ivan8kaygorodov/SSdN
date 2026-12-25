import DNov.PI2

/-!
# §7: Proposition `prop:piNF` (A)

A multilinear polynomial `f = ∑ c_w w` of degree `n` in `x_0, …, x_{n−1}` is an identity of
`𝐍(𝓕, d)` iff `C_T(f) = 0` for every `T` with `d^{⌊(n−|T|)/2⌋} ≠ 0` (equivalently `n − |T| < 2ν`,
`ν` the nilpotency index of `d`).
-/

set_option linter.unusedSectionVars false

namespace DNov

open Tr Classical

variable {K F : Type*} [Field K] [CommRing F] [Algebra K F]

/-- the value of a polynomial `f = ∑ c_w w` -/
noncomputable def evalP {V : Type*} [AddCommGroup V] [Module K V] (μ : Mult K V) (X : ℕ → V)
    (f : Tr →₀ K) : V := ∑ w ∈ f.support, f w • eval μ X w

/-- `C_T(f) = ∑_{w : σ(w) = T \ {h(w)}} c_w` -/
noncomputable def CT (f : Tr →₀ K) (T : Finset ℕ) : K :=
  ∑ w ∈ f.support, if sig w = T.erase (hd w) then f w else 0

/-- multilinear of degree `n` in `x_0, …, x_{n−1}` -/
def IsML (n : ℕ) (f : Tr →₀ K) : Prop := ∀ w ∈ f.support, ML w ∧ vars w = Finset.range n

/-- subset Möbius inversion -/
lemma mobius {M : Type*} [AddCommGroup M] (U : Finset ℕ) (v : Finset ℕ → M)
    (h : ∀ S ⊆ U, ∑ T ∈ S.powerset, v T = 0) : ∀ T ⊆ U, v T = 0 := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hT
    have := h T hT
    rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self T)] at this
    rwa [Finset.sum_eq_zero (fun T' hT' => ih T' (Finset.ssubset_iff_subset_ne.2
      ⟨Finset.mem_powerset.1 (Finset.mem_of_mem_erase hT'), Finset.ne_of_mem_erase hT'⟩)
      ((Finset.mem_powerset.1 (Finset.mem_of_mem_erase hT')).trans hT)), add_zero] at this

/-- the monomial `α^T β^{T̄}` -/
noncomputable def monoT (n : ℕ) (T : Finset ℕ) (α β : ℕ → F) : F :=
  ∏ k ∈ Finset.range n, if k ∈ T then α k else β k

variable {n : ℕ} {f : Tr →₀ K} (hf : IsML n f)
include hf

lemma cP_mono {w : Tr} (hw : w ∈ f.support) (α β : ℕ → F) :
    cP w α β = monoT n (Tw w) α β := by
  rw [cP, monoT, ← (hf w hw).2]
  refine Finset.prod_congr rfl fun k hk => ?_
  simp [Tw, hk]
lemma cQ_mono {w : Tr} (hw : w ∈ f.support) (α β : ℕ → F) :
    cQ w α β = monoT n (Tw' w) α β := by
  rw [cQ, monoT, ← (hf w hw).2]
  refine Finset.prod_congr rfl fun k hk => ?_
  simp [Tw', hk]

/-- the second component of `f(X)`, grouped by `T_w` -/
lemma eval2 (d : F) (X : ℕ → F × F) :
    (evalP (NF (K := K) F d) X f).2 = ∑ T ∈ (Finset.range n).powerset,
      (∑ w ∈ f.support.filter (fun w => Tw w = T), f w) •
        (d ^ ((n - T.card) / 2) * monoT n T (fun k => (X k).1) (fun k => (X k).2)) := by
  rw [evalP, Prod.snd_sum]
  simp only [Prod.smul_snd]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Tw) (t := (Finset.range n).powerset)
    (fun w hw => Finset.mem_powerset.2 ((hf w hw).2 ▸ Tw_sub w))]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨hws, hwT⟩ := Finset.mem_filter.1 hw
  have := pp_card w (hf w hws).1
  rw [(hf w hws).2, Finset.card_range, hwT] at this
  rw [lem_pigenF d X w (hf w hws).1, cP_mono hf hws, hwT, show pp w = (n - T.card) / 2 by omega]

/-- the first component of `f(X)`, grouped by `T'_w` -/
lemma eval1 (d : F) (X : ℕ → F × F) :
    (evalP (NF (K := K) F d) X f).1 = ∑ T ∈ (Finset.range n).powerset,
      (∑ w ∈ f.support.filter (fun w => Tw' w = T), f w) •
        (d ^ ((n - T.card) / 2) * monoT n T (fun k => (X k).1) (fun k => (X k).2)) := by
  rw [evalP, Prod.fst_sum]
  simp only [Prod.smul_fst]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Tw') (t := (Finset.range n).powerset)
    (fun w hw => Finset.mem_powerset.2 ((hf w hw).2 ▸ Tw'_sub w))]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨hws, hwT⟩ := Finset.mem_filter.1 hw
  have := qq_card w (hf w hws).1
  rw [(hf w hws).2, Finset.card_range, hwT] at this
  rw [lem_pigenF d X w (hf w hws).1, cQ_mono hf hws, hwT, show qq w = (n - T.card) / 2 by omega]

/-- for `n − |T|` odd, the `T_w`-fibre sum is `C_T(f)` -/
lemma fiberP_eq {T : Finset ℕ} (hT : T ⊆ Finset.range n) (hpar : Odd (n - T.card)) :
    ∑ w ∈ f.support.filter (fun w => Tw w = T), f w = CT f T := by
  rw [CT, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hv := (hf w hw).2
  have hsi := sig_iff w (hv ▸ hT)
  have hc : T.card ≤ n := by simpa using Finset.card_le_card hT
  by_cases h1 : Tw w = T
  · rw [if_pos h1, if_pos (hsi.2 (Or.inl h1.symm))]
  · rw [if_neg h1, if_neg]
    intro h2
    rcases hsi.1 h2 with h | h
    · exact h1 h.symm
    · have := qq_card w (hf w hw).1
      rw [hv, Finset.card_range, ← h] at this
      obtain ⟨j, hj⟩ := hpar; omega

/-- for `n − |T|` even, the `T'_w`-fibre sum is `C_T(f)` -/
lemma fiberQ_eq {T : Finset ℕ} (hT : T ⊆ Finset.range n) (hpar : Even (n - T.card)) :
    ∑ w ∈ f.support.filter (fun w => Tw' w = T), f w = CT f T := by
  rw [CT, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hv := (hf w hw).2
  have hsi := sig_iff w (hv ▸ hT)
  have hc : T.card ≤ n := by simpa using Finset.card_le_card hT
  by_cases h1 : Tw' w = T
  · rw [if_pos h1, if_pos (hsi.2 (Or.inr h1.symm))]
  · rw [if_neg h1, if_neg]
    intro h2
    rcases hsi.1 h2 with h | h
    · have := pp_card w (hf w hw).1
      rw [hv, Finset.card_range, ← h] at this
      obtain ⟨j, hj⟩ := hpar; omega
    · exact h1 h.symm

/-- a fibre sum can be nonzero only for the right parity -/
lemma fiberP_par {T : Finset ℕ} (h : ∑ w ∈ f.support.filter (fun w => Tw w = T), f w ≠ 0) :
    Odd (n - T.card) ∧ T.card ≤ n := by
  obtain ⟨w, hw, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hws, hwT⟩ := Finset.mem_filter.1 hw
  have := pp_card w (hf w hws).1
  rw [(hf w hws).2, Finset.card_range, hwT] at this
  exact ⟨⟨pp w, by omega⟩, by omega⟩
lemma fiberQ_par {T : Finset ℕ} (h : ∑ w ∈ f.support.filter (fun w => Tw' w = T), f w ≠ 0) :
    Even (n - T.card) ∧ T.card ≤ n := by
  obtain ⟨w, hw, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hws, hwT⟩ := Finset.mem_filter.1 hw
  have := qq_card w (hf w hws).1
  rw [(hf w hws).2, Finset.card_range, hwT] at this
  exact ⟨⟨qq w, by omega⟩, by omega⟩

lemma monoT_ind (S : Finset ℕ) (hS : S ⊆ Finset.range n) (T : Finset ℕ) (hT : T ⊆ Finset.range n) :
    monoT n T (fun k => if k ∈ S then (1 : F) else 0) (fun _ => 1) = if T ⊆ S then 1 else 0 := by
  rw [monoT]
  have : ∀ k ∈ Finset.range n, (if k ∈ T then (if k ∈ S then (1 : F) else 0) else 1) =
      if (k ∈ T → k ∈ S) then 1 else 0 := fun k _ => by
    by_cases h1 : k ∈ T <;> by_cases h2 : k ∈ S <;> simp [h1, h2]
  rw [Finset.prod_congr rfl this, Finset.prod_boole]
  congr 1
  apply propext; constructor
  · intro h k hk; exact h k (hT hk) hk
  · intro h k _ hk; exact h hk

/-- **Proposition `prop:piNF` (A)** -/
theorem prop_piNF_A [Nontrivial F] (d : F) :
    (∀ X, evalP (NF (K := K) F d) X f = 0) ↔
      ∀ T ⊆ Finset.range n, d ^ ((n - T.card) / 2) ≠ 0 → CT f T = 0 := by
  constructor
  · intro hid T hT hdT
    -- Möbius inversion with `α = 1_S`, `β = 1`
    let XS : Finset ℕ → ℕ → F × F := fun S k => (if k ∈ S then 1 else 0, 1)
    have hsum : ∀ (v : Finset ℕ → F) (S : Finset ℕ), S ⊆ Finset.range n →
        ∑ T ∈ (Finset.range n).powerset, (if T ⊆ S then v T else 0) = ∑ T ∈ S.powerset, v T := by
      intro v S hS
      rw [← Finset.sum_filter]
      congr 1; ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans hS, h⟩⟩
    have hterm : ∀ (c : K) (e : F) (S T : Finset ℕ), S ⊆ Finset.range n → T ⊆ Finset.range n →
        c • (e * monoT n T (fun k => (XS S k).1) (fun k => (XS S k).2)) =
          if T ⊆ S then c • e else 0 := by
      intro c e S T hS hT
      rw [show (fun k => (XS S k).1) = fun k => if k ∈ S then (1 : F) else 0 from rfl,
        show (fun k => (XS S k).2) = fun _ => (1 : F) from rfl, monoT_ind hf S hS T hT]
      split_ifs <;> simp
    have vP : ∀ T ⊆ Finset.range n,
        (∑ w ∈ f.support.filter (fun w => Tw w = T), f w) • d ^ ((n - T.card) / 2) = 0 := by
      refine mobius (Finset.range n) _ fun S hS => ?_
      have := congrArg Prod.snd (hid (XS S))
      rw [eval2 hf, Prod.snd_zero, Finset.sum_congr rfl fun T hT =>
        hterm _ _ S T hS (Finset.mem_powerset.1 hT), hsum _ S hS] at this
      exact this
    have vQ : ∀ T ⊆ Finset.range n,
        (∑ w ∈ f.support.filter (fun w => Tw' w = T), f w) • d ^ ((n - T.card) / 2) = 0 := by
      refine mobius (Finset.range n) _ fun S hS => ?_
      have := congrArg Prod.fst (hid (XS S))
      rw [eval1 hf, Prod.fst_zero, Finset.sum_congr rfl fun T hT =>
        hterm _ _ S T hS (Finset.mem_powerset.1 hT), hsum _ S hS] at this
      exact this
    have finish : ∀ c : K, c • d ^ ((n - T.card) / 2) = 0 → c = 0 := by
      intro c hc
      by_contra hc0
      apply hdT
      have := congrArg (fun x => c⁻¹ • x) hc
      simpa [smul_smul, inv_mul_cancel₀ hc0] using this
    rcases Nat.even_or_odd (n - T.card) with hpar | hpar
    · rw [← fiberQ_eq hf hT hpar]; exact finish _ (vQ T hT)
    · rw [← fiberP_eq hf hT hpar]; exact finish _ (vP T hT)
  · intro hC X
    refine Prod.ext ?_ ?_
    · rw [eval1 hf, Prod.fst_zero]
      refine Finset.sum_eq_zero fun T hT => ?_
      by_cases h0 : ∑ w ∈ f.support.filter (fun w => Tw' w = T), f w = 0
      · rw [h0, zero_smul]
      · obtain ⟨hpar, -⟩ := fiberQ_par hf h0
        by_cases hd0 : d ^ ((n - T.card) / 2) = 0
        · rw [hd0, zero_mul, smul_zero]
        · rw [fiberQ_eq hf (Finset.mem_powerset.1 hT) hpar,
            hC T (Finset.mem_powerset.1 hT) hd0, zero_smul]
    · rw [eval2 hf, Prod.snd_zero]
      refine Finset.sum_eq_zero fun T hT => ?_
      by_cases h0 : ∑ w ∈ f.support.filter (fun w => Tw w = T), f w = 0
      · rw [h0, zero_smul]
      · obtain ⟨hpar, -⟩ := fiberP_par hf h0
        by_cases hd0 : d ^ ((n - T.card) / 2) = 0
        · rw [hd0, zero_mul, smul_zero]
        · rw [fiberP_eq hf (Finset.mem_powerset.1 hT) hpar,
            hC T (Finset.mem_powerset.1 hT) hd0, zero_smul]

end DNov
