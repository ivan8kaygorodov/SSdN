import DNov.RootLemma

/-!
# Lemma `lem:rnil` and fact (3) of §1.3

* `common_kernel` — operators that commute up to scalars and are locally nilpotent on a nonzero
  invariant subspace `W` have a common nonzero kernel vector in `W`;
* `exists_common_eigvec` — fact (3) of §1.3;
* `not_le_sup_range` — for such a family of nilpotent operators, `W ⊄ ∑ Tᵢ(W)` when `W ≠ 0`;
* `lem_rnil`, `lem_rnil_super` — Lemma `lem:rnil`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module Module.End

variable {K : Type*} [Field K]

section kernel

variable {M : Type*} [AddCommGroup M] [Module K M]

lemma exists_ker_vec {T : End K M} {w : M} (hw : w ≠ 0) (hk : ∃ k, (T ^ k) w = 0) :
    ∃ j, (T ^ j) w ≠ 0 ∧ T ((T ^ j) w) = 0 := by
  classical
  let k := Nat.find hk
  have hk0 : k ≠ 0 := fun h => hw (by have := Nat.find_spec hk; rw [show Nat.find hk = 0 from h] at this; simpa using this)
  refine ⟨k - 1, Nat.find_min hk (by omega), ?_⟩
  rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk0)]
  exact Nat.find_spec hk

theorem common_kernel (Ts : List (End K M)) :
    ∀ W : Submodule K M,
    (∀ T ∈ Ts, ∀ S ∈ Ts, ∃ c : K, T * S = c • (S * T)) →
    (∀ T ∈ Ts, ∀ w ∈ W, T w ∈ W) →
    (∀ T ∈ Ts, ∀ w ∈ W, ∃ k, (T ^ k) w = 0) →
    (∃ w ∈ W, w ≠ 0) → ∃ w ∈ W, w ≠ 0 ∧ ∀ T ∈ Ts, T w = 0 := by
  induction Ts with
  | nil => intro W _ _ _ hW; obtain ⟨w, hw, h0⟩ := hW; exact ⟨w, hw, h0, by simp⟩
  | cons T Ts ih =>
    intro W hsc hinv hnil hW
    obtain ⟨w0, hw0, h0⟩ := hW
    obtain ⟨j, hj0, hjT⟩ := exists_ker_vec h0 (hnil T (by simp) w0 hw0)
    have hpow : ∀ i, (T ^ i) w0 ∈ W := by
      intro i
      induction i with
      | zero => simpa using hw0
      | succ i ihi => rw [pow_succ', Module.End.mul_apply]; exact hinv T (by simp) _ ihi
    let W' := W ⊓ LinearMap.ker T
    obtain ⟨w, hw, hne, hall⟩ := ih W'
      (fun A hA B hB => hsc A (by simp [hA]) B (by simp [hB]))
      (fun S hS w hw => by
        refine ⟨hinv S (by simp [hS]) w hw.1, ?_⟩
        obtain ⟨c, hc⟩ := hsc T (by simp) S (by simp [hS])
        have := congrArg (fun f : End K M => f w) hc
        simp only [Module.End.mul_apply, LinearMap.smul_apply] at this
        show T (S w) = 0
        rw [this, LinearMap.mem_ker.1 hw.2, map_zero, smul_zero])
      (fun S hS w hw => hnil S (by simp [hS]) w hw.1)
      ⟨_, ⟨hpow j, hjT⟩, hj0⟩
    refine ⟨w, hw.1, hne, fun S hS => ?_⟩
    rcases List.mem_cons.1 hS with rfl | hS
    · exact hw.2
    · exact hall S hS

end kernel

section dual

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- a family of scalar-commuting nilpotent operators cannot map a nonzero invariant subspace onto
itself: `W ⊄ ∑ T(W)` -/
theorem not_le_sup_range (Ts : List (End K V)) (W : Submodule K V)
    (hsc : ∀ T ∈ Ts, ∀ S ∈ Ts, ∃ c : K, T * S = c • (S * T))
    (hinv : ∀ T ∈ Ts, ∀ w ∈ W, T w ∈ W) (hnil : ∀ T ∈ Ts, IsNilpotent T) (hW : W ≠ ⊥) :
    ¬ W ≤ ⨆ T ∈ Ts, W.map T := by
  intro hle
  -- restricted operators and their transposes
  let res : ∀ T ∈ Ts, End K W := fun T hT => T.restrict (fun w hw => hinv T hT w hw)
  classical
  let D : End K V → End K (Module.Dual K W) := fun T =>
    if hT : T ∈ Ts then Module.Dual.transpose (R := K) (res T hT) else 0
  let Ds : List (End K (Module.Dual K W)) := Ts.attach.map fun T => D T.1
  have hD : ∀ T (hT : T ∈ Ts) (φ : Module.Dual K W) (w : W), D T φ w = φ (res T hT w) := by
    intro T hT φ w; simp [D, hT, Module.Dual.transpose_apply]
  have hres : ∀ T (hT : T ∈ Ts) (w : W), (res T hT w : V) = T w := fun _ _ _ => rfl
  obtain ⟨w0, hw0, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨φ0, hφ0⟩ : ∃ φ : Module.Dual K W, φ ⟨w0, hw0⟩ ≠ 0 := by
    by_contra hc
    push Not at hc
    have := (Module.forall_dual_apply_eq_zero_iff K (⟨w0, hw0⟩ : W)).1 hc
    exact h0 (by simpa using congrArg Subtype.val this)
  obtain ⟨φ, -, hφ, hall⟩ := common_kernel Ds ⊤
    (by
      intro A hA B hB
      simp only [Ds, List.mem_map, List.mem_attach, true_and] at hA hB
      obtain ⟨⟨T, hT⟩, rfl⟩ := hA
      obtain ⟨⟨S, hS⟩, rfl⟩ := hB
      obtain ⟨c, hc⟩ := hsc S hS T hT
      refine ⟨c, LinearMap.ext fun ψ => LinearMap.ext fun w => ?_⟩
      simp only [Module.End.mul_apply, LinearMap.smul_apply, hD _ hT, hD _ hS]
      have : res S hS (res T hT w) = c • res T hT (res S hS w) := by
        apply Subtype.ext
        simp only [hres, Submodule.coe_smul]
        have := congrArg (fun f : End K V => f w) hc
        simpa [Module.End.mul_apply] using this
      rw [this, map_smul, smul_eq_mul])
    (by intros; trivial)
    (by
      intro A hA ψ _
      simp only [Ds, List.mem_map, List.mem_attach, true_and] at hA
      obtain ⟨⟨T, hT⟩, rfl⟩ := hA
      obtain ⟨k, hk⟩ := hnil T hT
      refine ⟨k, LinearMap.ext fun w => ?_⟩
      have : ∀ (j : ℕ) (ψ : Module.Dual K W) (w : W),
          ((D T) ^ j) ψ w = ψ (((res T hT) ^ j) w) := by
        intro j
        induction j with
        | zero => intro ψ w; simp
        | succ j ih =>
          intro ψ w
          rw [pow_succ, Module.End.mul_apply, ih, hD _ hT, pow_succ', Module.End.mul_apply]
      rw [this]
      have : ((res T hT) ^ k) w = 0 := by
        apply Subtype.ext
        have e : ∀ (j : ℕ) (w : W), ((((res T hT) ^ j) w : W) : V) = (T ^ j) w := by
          intro j
          induction j with
          | zero => intro w; simp
          | succ j ih => intro w; rw [pow_succ', Module.End.mul_apply, hres T hT, ih, pow_succ',
              Module.End.mul_apply]
        rw [e, hk]; simp
      rw [this]; simp)
    ⟨φ0, trivial, fun h => hφ0 (by rw [h]; rfl)⟩
  apply hφ
  -- `φ` vanishes on `∑ T(W) ⊇ W`
  have hS : (⨆ T ∈ Ts, W.map T) ≤ (LinearMap.ker φ).map W.subtype := by
    refine iSup₂_le fun T hT => ?_
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨res T hT ⟨u, hu⟩, ?_, rfl⟩
    have := hall (D T) (by simp only [Ds, List.mem_map, List.mem_attach, true_and]; exact ⟨⟨T, hT⟩, rfl⟩)
    have := congrArg (fun f : Module.Dual K W => f ⟨u, hu⟩) this
    simpa [hD _ hT] using this
  refine LinearMap.ext fun w => ?_
  obtain ⟨v, hv, hvw⟩ := hS (hle w.2)
  rw [show w = v from Subtype.ext hvw.symm]
  exact hv

end dual

section rnil

lemma zmod2_eq_one {i : ZMod 2} (h : i ≠ 0) : i = 1 := by
  fin_cases i
  · exact absurd rfl h
  · rfl

variable {V : Type*} [AddCommGroup V] [Module K V] {μ : Mult K V}

lemma rpow_succ_le (n : ℕ) : rpow μ (n + 1) ≤ rpow μ n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    rw [rpow]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, hu, x, rfl⟩
    exact Submodule.subset_span ⟨u, ih hu, x, rfl⟩

lemma mul_mem_rpow {n : ℕ} {u : V} (hu : u ∈ rpow μ n) (x : V) : μ u x ∈ rpow μ (n + 1) :=
  Submodule.subset_span ⟨u, hu, x, rfl⟩

lemma pow_R_mem_rpow (x v : V) (n : ℕ) : ((R μ x) ^ n) v ∈ rpow μ n := by
  induction n with
  | zero => trivial
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact mul_mem_rpow ih x

lemma isNilpotent_R_of_rightNil (h : IsRightNil μ) (x : V) : IsNilpotent (R μ x) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, LinearMap.ext fun v => by
    have := pow_R_mem_rpow (μ := μ) x v k; rw [hk] at this; simpa using this⟩

variable [FiniteDimensional K V]

/-- the core of `lem:rnil`: a spanning list whose right multiplications commute up to scalars and
are nilpotent gives right nilpotency -/
theorem rightNil_of_list (bs : List V) (hspan : Submodule.span K {v | v ∈ bs} = ⊤)
    (hsc : ∀ a ∈ bs, ∀ b ∈ bs, ∃ c : K, R μ a * R μ b = c • (R μ b * R μ a))
    (hnil : ∀ a ∈ bs, IsNilpotent (R μ a)) : IsRightNil μ := by
  let Ts := bs.map (R μ)
  have hTs : ∀ T ∈ Ts, ∃ a ∈ bs, T = R μ a := fun T hT => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hT; exact ⟨a, ha, rfl⟩
  have hstep : ∀ n, rpow μ (n + 1) ≤ ⨆ T ∈ Ts, (rpow μ n).map T := by
    intro n
    rw [rpow]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, hu, x, rfl⟩
    have hx : x ∈ Submodule.span K {v | v ∈ bs} := hspan ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem a ha => exact Submodule.mem_iSup_of_mem (R μ a) (Submodule.mem_iSup_of_mem
        (List.mem_map.2 ⟨a, ha, rfl⟩) ⟨u, hu, rfl⟩)
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hlt : ∀ n, rpow μ n ≠ ⊥ → rpow μ (n + 1) < rpow μ n := by
    intro n hn
    refine lt_of_le_of_ne (rpow_succ_le n) fun heq => ?_
    apply not_le_sup_range Ts (rpow μ n)
      (fun T hT S hS => by
        obtain ⟨a, ha, rfl⟩ := hTs T hT; obtain ⟨b, hb, rfl⟩ := hTs S hS; exact hsc a ha b hb)
      (fun T hT w hw => by
        obtain ⟨a, ha, rfl⟩ := hTs T hT; exact rpow_succ_le n (mul_mem_rpow hw a))
      (fun T hT => by obtain ⟨a, ha, rfl⟩ := hTs T hT; exact hnil a ha) hn
    exact heq ▸ hstep n
  have key : ∀ n, rpow μ n = ⊥ ∨ finrank K (rpow μ n) + n ≤ finrank K V := by
    intro n
    induction n with
    | zero => right; simp only [add_zero]; exact Submodule.finrank_le _
    | succ n ih =>
      by_cases h0 : rpow μ (n + 1) = ⊥
      · exact Or.inl h0
      right
      have hn : rpow μ n ≠ ⊥ := fun h => h0 (eq_bot_iff.2 (h ▸ rpow_succ_le n))
      have := Submodule.finrank_lt_finrank_of_lt (hlt n hn)
      rcases ih with h | h
      · exact absurd h hn
      · omega
  refine ⟨finrank K V + 1, ?_⟩
  rcases key (finrank K V + 1) with h | h
  · exact h
  · omega

/-- Lemma `lem:rnil`, algebra case: with pairwise commuting right multiplications, `𝔄` is right
nilpotent iff all `R_x` are nilpotent -/
theorem lem_rnil (hR : RComm μ) : IsRightNil μ ↔ ∀ x, IsNilpotent (R μ x) := by
  refine ⟨isNilpotent_R_of_rightNil, fun h => ?_⟩
  let b := Module.finBasis K V
  refine rightNil_of_list (List.ofFn b) ?_ (fun a _ c _ => ⟨1, by rw [one_smul]; exact hR a c⟩)
    (fun a _ => h a)
  rw [show {v | v ∈ List.ofFn b} = Set.range b by ext; simp [List.mem_ofFn]]
  exact b.span_eq

/-- Lemma `lem:rnil` (superalgebras): if `R_x R_y = (−1)^{|x||y|} R_y R_x` for homogeneous `x, y`,
then `𝔄` is right nilpotent iff `R_x` is nilpotent for every even `x` -/
theorem lem_rnil_super [CharZero K] (G : Grading μ)
    (hS : ∀ i j x y, x ∈ G.part i → y ∈ G.part j → R μ x * R μ y = sgn (K := K) i j • (R μ y * R μ x)) :
    IsRightNil μ ↔ ∀ x ∈ G.part 0, IsNilpotent (R μ x) := by
  refine ⟨fun h x _ => isNilpotent_R_of_rightNil h x, fun h => ?_⟩
  let b0 := Module.finBasis K (G.part 0)
  let b1 := Module.finBasis K (G.part 1)
  let bs : List V := (List.ofFn fun i => (b0 i : V)) ++ List.ofFn fun i => (b1 i : V)
  have hmem : ∀ a ∈ bs, ∃ i, a ∈ G.part i := by
    intro a ha
    simp only [bs, List.mem_append, List.mem_ofFn] at ha
    rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨0, (b0 i).2⟩
    · exact ⟨1, (b1 i).2⟩
  refine rightNil_of_list bs ?_ (fun a ha c hc => ?_) (fun a ha => ?_)
  · rw [eq_top_iff, ← G.compl.sup_eq_top]
    refine sup_le ?_ ?_
    · intro v hv
      have : (⟨v, hv⟩ : G.part 0) ∈ Submodule.span K (Set.range b0) := b0.span_eq ▸ Submodule.mem_top
      have := Submodule.apply_mem_span_image_of_mem_span (G.part 0).subtype this
      refine Submodule.span_mono ?_ (by simpa [← Set.range_comp] using this)
      rintro _ ⟨i, rfl⟩; simp [bs, List.mem_ofFn]
    · intro v hv
      have : (⟨v, hv⟩ : G.part 1) ∈ Submodule.span K (Set.range b1) := b1.span_eq ▸ Submodule.mem_top
      have := Submodule.apply_mem_span_image_of_mem_span (G.part 1).subtype this
      refine Submodule.span_mono ?_ (by simpa [← Set.range_comp] using this)
      rintro _ ⟨i, rfl⟩; simp [bs, List.mem_ofFn]
  · obtain ⟨i, hi⟩ := hmem a ha
    obtain ⟨j, hj⟩ := hmem c hc
    exact ⟨_, hS i j a c hi hj⟩
  · obtain ⟨i, hi⟩ := hmem a ha
    by_cases h0 : i = 0
    · subst h0; exact h a hi
    · have hi1 : i = 1 := zmod2_eq_one h0
      subst hi1
      refine ⟨2, ?_⟩
      have := hS 1 1 a a hi hi
      simp only [sgn, and_self, if_true, neg_smul, one_smul] at this
      have h2 : (2 : K) • (R μ a * R μ a) = 0 := by rw [two_smul]; nth_rw 1 [this]; abel
      rw [pow_two]
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- fact (3) of §1.3: every nonzero root subspace contains a common eigenvector -/
theorem exists_common_eigvec [IsAlgClosed K] (hR : RComm μ) (l : Module.Dual K V)
    (hl : rsD μ l ≠ ⊥) : ∃ w ∈ rs μ l, w ≠ 0 ∧ ∀ y, μ w y = l y • w := by
  let b := Module.finBasis K V
  let Ts := List.ofFn fun i => R μ (b i) - l (b i) • (1 : End K V)
  obtain ⟨w, hw, h0, hall⟩ := common_kernel Ts (rs μ l)
    (fun T hT S hS => by
      simp only [Ts, List.mem_ofFn] at hT hS
      obtain ⟨i, rfl⟩ := hT; obtain ⟨j, rfl⟩ := hS
      refine ⟨1, ?_⟩
      rw [one_smul]
      have := hR (b i) (b j)
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, this]
      module)
    (fun T hT w hw => by
      simp only [Ts, List.mem_ofFn] at hT
      obtain ⟨i, rfl⟩ := hT
      simpa using rs_sub_smul_mem hR hw (b i) 1)
    (fun T hT w hw => by
      simp only [Ts, List.mem_ofFn] at hT
      obtain ⟨i, rfl⟩ := hT
      exact (mem_rs.1 hw) (b i))
    (Submodule.exists_mem_ne_zero_of_ne_bot hl)
  refine ⟨w, hw, h0, fun y => ?_⟩
  have hi : ∀ i, μ w (b i) = l (b i) • w := fun i => by
    have := hall _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, R_apply,
      sub_eq_zero] at this
    exact this
  conv_lhs => rw [← b.sum_repr y]
  conv_rhs => rw [← b.sum_repr y]
  simp only [map_sum, map_smul, hi, Finset.sum_smul, smul_smul, smul_eq_mul]

/-- the restriction of `μ` to a subalgebra -/
def subMult (μ : Mult K V) (I : Submodule K V) (hI : ∀ x ∈ I, ∀ y ∈ I, μ x y ∈ I) : Mult K I :=
  LinearMap.mk₂ K (fun x y => ⟨μ x y, hI _ x.2 _ y.2⟩)
    (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)

@[simp] lemma subMult_coe (I : Submodule K V) (hI : ∀ x ∈ I, ∀ y ∈ I, μ x y ∈ I) (x y : I) :
    ((subMult μ I hI x y : I) : V) = μ x y := rfl

lemma pow_index_eq_zero (f : End K V) {x : V} (hx : x ∈ f.maxGenEigenspace 0) :
    (f ^ maxGenEigenspaceIndex f 0) x = 0 := by
  rw [maxGenEigenspace_eq] at hx
  have := mem_genEigenspace_nat.1 hx
  simpa using this

/-- `cor:roots` (D), first claim -/
theorem cor_roots_D [IsAlgClosed K] (hR : RComm μ) :
    IsRightNil μ ↔ ∀ l : Module.Dual K V, rsD μ l ≠ ⊥ → l = 0 := by
  rw [lem_rnil hR]
  constructor
  · intro h l hl
    have h0 : rsD μ 0 = ⊤ := eq_top_iff.2 fun x _ => mem_rs.2 fun y => by
      obtain ⟨k, hk⟩ := h y
      exact ⟨k, by simp [hk]⟩
    by_contra hne
    apply hl
    have : Disjoint (rsD μ l) (rsD μ 0) := (root_decompD hR).2.pairwiseDisjoint hne
    rw [h0, disjoint_top] at this
    exact this
  · intro h y
    have h0 : rsD μ 0 = ⊤ := by
      rw [eq_top_iff, ← (root_decompD hR).1]
      refine iSup_le fun l => ?_
      by_cases hl : rsD μ l = ⊥
      · rw [hl]; exact bot_le
      · rw [h l hl]
    refine ⟨maxGenEigenspaceIndex (R μ y) 0, LinearMap.ext fun x => ?_⟩
    have hx : x ∈ rs μ (0 : Module.Dual K V) := (h0 ▸ Submodule.mem_top : x ∈ rsD μ 0)
    have := (Submodule.mem_iInf _).1 hx y
    simpa using pow_index_eq_zero (R μ y) (by simpa using this)

lemma rs_zero_closed (hR : RComm μ) :
    ∀ x ∈ rsD μ 0, ∀ y ∈ rsD μ 0, μ x y ∈ rsD μ 0 :=
  fun x hx y _ => rs_invariant hR _ y hx

/-- `cor:roots` (D), second claim: `𝔄₀` (an ideal for `δ ≠ 0`, `cor_roots_C`) is right nilpotent -/
theorem cor_roots_D_zero (hR : RComm μ) :
    IsRightNil (subMult μ (rsD μ 0) (rs_zero_closed hR)) := by
  rw [lem_rnil]
  · intro x
    refine ⟨maxGenEigenspaceIndex (R μ x) 0, LinearMap.ext fun w => Subtype.ext ?_⟩
    have e : ∀ (k : ℕ) (w : rsD μ 0),
        (((R (subMult μ (rsD μ 0) (rs_zero_closed hR)) x) ^ k) w : V) = ((R μ x) ^ k) w := by
      intro k
      induction k with
      | zero => intro w; simp
      | succ k ih => intro w; rw [pow_succ', Module.End.mul_apply, R_apply, subMult_coe, ih,
          pow_succ', Module.End.mul_apply, R_apply]
    rw [e]
    have := (Submodule.mem_iInf _).1 w.2 x
    simpa using pow_index_eq_zero (R μ x) (by simpa using this)
  · intro y z
    ext w
    have := congrArg (fun f : End K V => f w) (hR y z)
    simpa [Module.End.mul_apply] using this

end rnil

end DNov
