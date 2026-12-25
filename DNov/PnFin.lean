import DNov.Tthm

/-!
# §7: `P_n` is finite-dimensional; codimensions of varieties given by identities

* `Pn_fd`: there are finitely many multilinear monomials of degree `n`;
* `codimV S n = dim P_n / (P_n ∩ T-ideal(S))`, the codimension of the variety defined by `S`;
* `codimN_le_codimV`: an algebra satisfying `S` has codimensions `≤` those of the variety.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Tr Classical Module

universe u

variable {K : Type u} [Field K]

namespace Tr

/-- number of leaves -/
def size : Tr → ℕ
  | leaf _ => 1
  | node u v => size u + size v

lemma size_pos : ∀ w : Tr, 1 ≤ size w
  | leaf _ => le_rfl
  | node u _ => (size_pos u).trans (Nat.le_add_right _ _)

lemma size_ML : ∀ w : Tr, ML w → size w = (vars w).card
  | leaf _, _ => by simp [size, vars]
  | node u v, ⟨hu, hv, hd⟩ => by
    rw [size, vars, Finset.card_union_of_disjoint hd, size_ML u hu, size_ML v hv]

lemma vars_node_sub {u v : Tr} {s : Finset ℕ} (h : vars (node u v) ⊆ s) :
    vars u ⊆ s ∧ vars v ⊆ s :=
  ⟨Finset.subset_union_left.trans h, Finset.subset_union_right.trans h⟩

/-- monomials with at most `m` leaves, all in `[n]`, form a finite set -/
lemma finite_trees (n : ℕ) : ∀ m : ℕ, {w : Tr | size w ≤ m ∧ vars w ⊆ Finset.range n}.Finite := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hsub : {w : Tr | size w ≤ m ∧ vars w ⊆ Finset.range n} ⊆
        (Set.range (fun k : Fin n => leaf k)) ∪
          ⋃ a ∈ Finset.range m, ⋃ b ∈ Finset.range m,
            (fun p : Tr × Tr => node p.1 p.2) ''
              ({w : Tr | size w ≤ a ∧ vars w ⊆ Finset.range n} ×ˢ
                {w : Tr | size w ≤ b ∧ vars w ⊆ Finset.range n}) := by
      rintro w ⟨hs, hv⟩
      cases w with
      | leaf k =>
        left; simp only [vars, Finset.singleton_subset_iff, Finset.mem_range] at hv
        exact ⟨⟨k, hv⟩, rfl⟩
      | node u v =>
        right
        obtain ⟨hu, hv'⟩ := vars_node_sub hv
        have h1 := size_pos u; have h2 := size_pos v
        simp only [size] at hs
        simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_image, Set.mem_prod, Set.mem_setOf_eq]
        exact ⟨size u, by omega, size v, by omega, ⟨u, v⟩, ⟨⟨le_rfl, hu⟩, ⟨le_rfl, hv'⟩⟩, rfl⟩
    refine Set.Finite.subset ?_ hsub
    refine (Set.finite_range _).union (Set.Finite.biUnion (Finset.finite_toSet _) fun a ha =>
      Set.Finite.biUnion (Finset.finite_toSet _) fun b hb => ?_)
    exact ((ih a (Finset.mem_range.1 ha)).prod (ih b (Finset.mem_range.1 hb))).image _

end Tr

/-- `P_n` is finite-dimensional -/
instance Pn_fd (n : ℕ) : FiniteDimensional K (Pn (K := K) n) := by
  let S : Set Tr := {w : Tr | size w ≤ n ∧ vars w ⊆ Finset.range n}
  have hS : S.Finite := finite_trees n n
  have hle : Pn (K := K) n ≤ Finsupp.supported K K S := by
    intro f hf w hw
    have := hf w hw
    exact ⟨by rw [size_ML w this.1, this.2, Finset.card_range], this.2.le⟩
  haveI : Finite S := hS.to_subtype
  haveI : FiniteDimensional K (Finsupp.supported K K S) :=
    LinearEquiv.finiteDimensional (Finsupp.supportedEquivFinsupp S).symm
  exact Submodule.finiteDimensional_of_le hle

/-- the codimension of the variety defined (inside nonassociative algebras) by the identities `S`:
`dim P_n / (P_n ∩ T-ideal(S))` -/
noncomputable def codimV (S : Set (Tr →₀ K)) (n : ℕ) : ℕ :=
  finrank K (Submodule.map (consSub S).mkQ (Pn (K := K) n))

/-- an algebra satisfying `S` has codimensions bounded by those of the variety defined by `S` -/
theorem codimN_le_codimV {V : Type*} [AddCommGroup V] [Module K V] (μ : Mult K V)
    {S : Set (Tr →₀ K)} (hS : ∀ s ∈ S, IsIdent μ s) (n : ℕ) : codimN μ n ≤ codimV S n := by
  have hker : consSub S ≤ LinearMap.ker (evMap μ) := fun f hf => by
    rw [LinearMap.mem_ker, evMap_zero]; exact cons_sound μ hS hf
  let L := (consSub S).liftQ (evMap μ) hker
  have hmap : Submodule.map L (Submodule.map (consSub S).mkQ (Pn (K := K) n)) =
      Submodule.map (evMap μ) (Pn n) := by
    rw [← Submodule.map_comp, Submodule.liftQ_mkQ]
  unfold codimN codimV
  rw [← hmap]
  exact Submodule.finrank_map_le _ _

end DNov
