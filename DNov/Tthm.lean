import DNov.Tcons

/-!
# §7: **`prop:piNF` (C)**: every identity of `𝐍(𝓕,d)` (`d^ν = 0`) is a consequence of
(eq:anov), (eq:rc) and (eq:L2nu)

The cited input is [ks26, Theorem 6] in the form `ksT`: every multilinear identity of `𝐒₂` is a
consequence of (eq:anov) and (eq:rc). The monomials `wS S` with `|[n] \ S| ≥ 2ν` begin with a
left-normed chain of length `≥ 2ν` and are therefore consequences of (eq:L2nu) directly.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Tr Classical Module

universe u

variable {K : Type u} [Field K] {n : ℕ}

lemma wS_cons {ν : ℕ} (hν : 1 ≤ ν) {S : Finset ℕ} (hS : S ⊆ Finset.range n) (h1 : S.Nonempty)
    (h2 : (Finset.range n \ S).Nonempty) (hc : 2 * ν ≤ n - S.card) :
    Cons {L2nuP (K := K) ν} (Finsupp.single (wS (n := n) S h1 h2) 1) := by
  rw [wS, ksMon]
  refine cons_ln hν _ _ _ ?_
  rw [Finset.length_sort, Finset.card_erase_of_mem ((Finset.range n \ S).min'_mem h2),
    Finset.card_sdiff_of_subset hS, Finset.card_range]
  have := Finset.card_pos.2 h2
  rw [Finset.card_sdiff_of_subset hS, Finset.card_range] at this
  omega

/-- vectors of `𝒱_n` supported on `{T : n − |T| ≥ 2ν}` come from consequences of (eq:L2nu) -/
theorem span_L2nu {ν : ℕ} (hν : 1 ≤ ν) (hn : 2 ≤ n) :
    ∀ φ ∈ Vn (K := K) n, (∀ T : Sub n, n - T.1.card < 2 * ν → φ T = 0) →
      φ ∈ Submodule.map (Cmap (K := K) n) (Pn n ⊓ consSub {L2nuP ν}) := by
  set M := Submodule.map (Cmap (K := K) n) (Pn n ⊓ consSub {L2nuP ν})
  have hcard : ∀ T : Sub n, T.1.card ≤ n := fun T => by
    simpa using Finset.card_le_card (Finset.mem_powerset.1 T.2)
  have gmem : ∀ S : Sub n, 2 * ν ≤ n - S.1.card → gS (K := K) n S ∈ M := by
    intro S hS
    unfold gS; split_ifs with h
    · exact ⟨_, ⟨fun w hw => by
          rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hw
          subst hw
          exact ⟨ksMon_ML (wS_nodup (Finset.mem_powerset.1 S.2) h.1 h.2),
            wS_vars (Finset.mem_powerset.1 S.2) h.1 h.2⟩,
        wS_cons hν (Finset.mem_powerset.1 S.2) h.1 h.2 hS⟩, rfl⟩
    · exact M.zero_mem
  have key : ∀ k, ∀ φ ∈ Vn (K := K) n, (∀ T : Sub n, n - T.1.card < 2 * ν → φ T = 0) →
      (∀ T : Sub n, k < T.1.card → φ T = 0) → φ ∈ M := by
    intro k
    induction k with
    | zero =>
      intro φ hφ _ hsupp
      have hzero : φ = 0 := by
        have h0 := hφ.2
        let emp : Sub n := ⟨∅, Finset.empty_mem_powerset _⟩
        rw [Finset.sum_eq_single emp (fun T _ hT => by
            rw [hsupp T (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2
              (fun e => hT (Subtype.ext e)))), mul_zero])
          (by simp)] at h0
        simp [emp] at h0
        funext T
        by_cases hT : T.1 = ∅
        · rw [show T = emp from Subtype.ext hT]; exact h0
        · exact hsupp T (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hT))
      rw [hzero]; exact M.zero_mem
    | succ k ih =>
      intro φ hφ htri hsupp
      let A := Finset.univ.filter (fun S : Sub n => S.1.card = k + 1 ∧ 2 * ν ≤ n - S.1.card)
      let ψ := ∑ S ∈ A, φ S • gS (K := K) n S
      have hψM : ψ ∈ M := M.sum_mem fun S hS => M.smul_mem _ (gmem S (Finset.mem_filter.1 hS).2.2)
      have hψV : ψ ∈ Vn (K := K) n :=
        map_le_Vn hn (Submodule.map_mono inf_le_left hψM)
      have hA : ∀ S ∈ A, S.1.Nonempty ∧ (Finset.range n \ S.1).Nonempty := by
        intro S hS
        obtain ⟨hc, hne⟩ := (Finset.mem_filter.1 hS).2
        refine ⟨Finset.card_pos.1 (by omega), ?_⟩
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.mem_powerset.1 S.2),
          Finset.card_range]
        omega
      have hval : ∀ T : Sub n, ψ T = ∑ S ∈ A, φ S * gS (K := K) n S T := fun T => by
        simp [ψ, Finset.sum_apply]
      have htri' : ∀ T : Sub n, n - T.1.card < 2 * ν → (φ - ψ) T = 0 := by
        intro T hT
        rw [Pi.sub_apply, htri T hT, hval, Finset.sum_eq_zero, sub_zero]
        intro S hS
        have hS' := (Finset.mem_filter.1 hS).2
        rw [gS_apply_ne S T (fun e => by rw [e] at hT; omega) (by omega), mul_zero]
      have hrest : ∀ T : Sub n, k < T.1.card → (φ - ψ) T = 0 := by
        intro T hT
        rw [Pi.sub_apply, hval]
        by_cases hTk : T.1.card = k + 1
        · by_cases htr : n - T.1.card < 2 * ν
          · rw [htri T htr, Finset.sum_eq_zero, sub_zero]
            intro S hS
            have hS' := (Finset.mem_filter.1 hS).2
            rw [gS_apply_ne S T (fun e => by rw [e] at htr; omega) (by omega), mul_zero]
          · have hTA : T ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, hTk, by omega⟩
            rw [Finset.sum_eq_single T, gS_apply_self T (hA T hTA), mul_one, sub_self]
            · intro S hS hST
              have hS' := (Finset.mem_filter.1 hS).2
              rw [gS_apply_ne S T (fun e => hST (Subtype.ext e).symm) (by omega), mul_zero]
            · intro h; exact absurd hTA h
        · have hT2 : k + 1 < T.1.card := by omega
          rw [hsupp T hT2, Finset.sum_eq_zero, sub_zero]
          intro S hS
          have hS' := (Finset.mem_filter.1 hS).2
          rw [gS_apply_ne S T (fun e => by rw [e] at hT2; omega) (by omega), mul_zero]
      have := ih (φ - ψ) (Submodule.sub_mem _ hφ hψV) htri' hrest
      have h2 := M.add_mem this hψM
      rwa [sub_add_cancel] at h2
  intro φ hφ htri
  exact key n φ hφ htri fun T hT => absurd hT (not_lt.2 (hcard T))

/-- **Proposition `prop:piNF` (C)**, first statement: for `d^ν = 0` (`ν` minimal, `ν ≥ 1`), a
multilinear polynomial of degree `n ≥ 2` is an identity of `𝐍(𝓕,d)` iff it is a consequence of
(eq:anov), (eq:rc) and (eq:L2nu) (given [ks26, Theorem 6] as `ksT`) -/
theorem prop_piNF_C_cons [CharZero K]
    (ksT : ∀ (m : ℕ) (g : Tr →₀ K), IsML m g → IsIdent (S2 (K := K)) g → Cons {anovP, rcP} g)
    {F : Type*} [CommRing F] [Algebra K F] [Nontrivial F] {d : F} {ν : ℕ} (hν1 : 1 ≤ ν)
    (hν : d ^ ν = 0) (hmin : ∀ e < ν, d ^ e ≠ 0) (hn : 2 ≤ n) {f : Tr →₀ K} (hf : IsML n f) :
    IsIdent (NF (K := K) F d) f ↔ Cons {anovP, rcP, L2nuP ν} f := by
  constructor
  · intro hid
    have hC := (prop_piNF_A_nu hf hν hmin).1 hid
    have hφ : Cmap (K := K) n f ∈ Vn n := map_le_Vn hn ⟨f, hf, rfl⟩
    obtain ⟨g, ⟨hgP, hgC⟩, hg⟩ := span_L2nu hν1 hn (Cmap n f) hφ fun T hT => by
      rw [Cmap_apply]; exact hC T.1 (Finset.mem_powerset.1 T.2) hT
    have hfg : (f - g) ∈ Pn (K := K) n := Submodule.sub_mem _ hf hgP
    have hS2 : IsIdent (S2 (K := K)) (f - g) := by
      rw [ident_iso S2iso, prop_piNF_A_nonnil (F := K) hfg (fun e => by simp)]
      intro T hT
      have := congrFun (show Cmap (K := K) n (f - g) = 0 by rw [map_sub, hg, sub_self])
        ⟨T, Finset.mem_powerset.2 hT⟩
      simpa [Cmap_apply] using this
    have h1 := cons_mono (show ({anovP, rcP} : Set (Tr →₀ K)) ⊆ {anovP, rcP, L2nuP ν} by
      intro x hx; rcases hx with rfl | rfl <;> simp) (ksT n _ hfg hS2)
    have h2 := cons_mono (show ({L2nuP ν} : Set (Tr →₀ K)) ⊆ {anovP, rcP, L2nuP ν} by simp) hgC
    have := Cons.add h1 h2
    rwa [sub_add_cancel] at this
  · intro h
    refine cons_sound _ (fun s hs => ?_) h
    rcases hs with rfl | rfl | rfl
    · exact anovP_ident (lem_NF_A d)
    · exact rcP_ident (lem_NF_A d)
    · intro X
      rw [evalP_lc, L2nuP, Finsupp.linearCombination_single, one_smul, prop_piNF_L2nu hν X]

/-- `prop:ks` (C), consequence form, under [ks26, Theorem 6]: the multilinear identities of `𝐒₂`
are exactly the consequences of (eq:anov) and (eq:rc) -/
theorem ks_C_cons [CharZero K]
    (ksT : ∀ (m : ℕ) (g : Tr →₀ K), IsML m g → IsIdent (S2 (K := K)) g → Cons {anovP, rcP} g)
    {f : Tr →₀ K} (hf : IsML n f) : IsIdent (S2 (K := K)) f ↔ Cons {anovP, rcP} f := by
  refine ⟨ksT n f hf, fun h => cons_sound _ (fun s hs => ?_) h⟩
  have hA : IsDNov (-1 : K) (S2 (K := K)) := by
    refine ⟨fun x y z => ?_, fun x y z => ?_⟩ <;> ext <;> simp [S2] <;> ring
  rcases hs with rfl | rfl
  · exact anovP_ident hA
  · exact rcP_ident hA

end DNov
