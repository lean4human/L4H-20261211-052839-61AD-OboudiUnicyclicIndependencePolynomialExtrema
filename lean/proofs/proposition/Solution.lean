import Target

open Classical


private def indSet {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ G.Adj a b

private noncomputable def indPoly {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) (x : ℝ) : ℝ :=
  ∑ S ∈ U.powerset, if indSet G S then x ^ S.card else 0

private noncomputable def indPolyP {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) : Polynomial ℝ :=
  ∑ S ∈ U.powerset, if indSet G S then Polynomial.X ^ S.card else 0

private lemma indPoly_eq_sum_filter {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) (x : ℝ) :
    indPoly G U x = ∑ S ∈ U.powerset.filter (indSet G), x ^ S.card := by
  unfold indPoly
  rw [Finset.sum_filter]

private lemma eval_indPolyP {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) (x : ℝ) :
    (indPolyP G U).eval x = indPoly G U x := by
  simp only [indPolyP, indPoly, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

private lemma continuous_indPoly {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) :
    Continuous (indPoly G U) := by
  have h : indPoly G U = fun x => (indPolyP G U).eval x := funext (fun x => (eval_indPolyP G U x).symm)
  rw [h]
  exact (indPolyP G U).continuous

private lemma indPoly_empty {V : Type*} [DecidableEq V] (G : SimpleGraph V) (x : ℝ) :
    indPoly G ∅ x = 1 := by
  simp [indPoly, indSet]

private lemma indPoly_singleton {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) (x : ℝ) :
    indPoly G {v} x = 1 + x := by
  rw [indPoly_eq_sum_filter]
  have h : ({v} : Finset V).powerset.filter (indSet G) = {∅, {v}} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hS, _⟩; exact hS
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
      · exact ⟨Or.inr rfl, fun a ha b hb hne => by
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hne
          exact absurd rfl hne⟩
  rw [h, Finset.sum_pair (Finset.empty_ne_singleton v)]
  simp

private lemma indPoly_zero {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) :
    indPoly G U 0 = 1 := by
  unfold indPoly
  rw [Finset.sum_eq_single ∅]
  · simp [indSet]
  · intro S _ hne
    have hpos : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    simp [zero_pow hpos]
  · intro h; exact absurd (Finset.empty_mem_powerset U) h

private lemma indPolyP_ne_zero {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) :
    indPolyP G U ≠ 0 := by
  intro h
  have h0 := eval_indPolyP G U 0
  rw [h, Polynomial.eval_zero, indPoly_zero] at h0
  norm_num at h0

private lemma indPoly_pos_of_nonneg {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    {x : ℝ} (hx : 0 ≤ x) : 0 < indPoly G U x := by
  unfold indPoly
  have hmem : (∅ : Finset V) ∈ U.powerset := Finset.empty_mem_powerset U
  have hle : (fun S : Finset V => if indSet G S then x ^ S.card else 0) ∅ ≤
      ∑ S ∈ U.powerset, if indSet G S then x ^ S.card else 0 := by
    apply Finset.single_le_sum (f := fun S : Finset V => if indSet G S then x ^ S.card else 0) _ hmem
    intro S _
    split_ifs
    · exact pow_nonneg hx _
    · exact le_rfl
  have h1 : (if indSet G (∅ : Finset V) then x ^ (∅ : Finset V).card else 0) = 1 := by
    simp [indSet]
  linarith

private noncomputable def closedNbhd {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) (v : V) : Finset V :=
  U.filter (fun w => w = v ∨ G.Adj v w)

private lemma mem_closedNbhd_self {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    {v : V} (hv : v ∈ U) : v ∈ closedNbhd G U v := by
  simp [closedNbhd, hv]

private lemma indPoly_erase_vertex {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    {v : V} (hv : v ∈ U) (x : ℝ) :
    indPoly G U x = indPoly G (U.erase v) x + x * indPoly G (U \ closedNbhd G U v) x := by
  rw [indPoly_eq_sum_filter, indPoly_eq_sum_filter, indPoly_eq_sum_filter]
  set F := U.powerset.filter (indSet G)
  have hpart : F = (F.filter (fun S => v ∉ S)) ∪ (F.filter (fun S => v ∈ S)) := by
    ext S; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (F.filter (fun S => v ∉ S)) (F.filter (fun S => v ∈ S)) := by
    rw [Finset.disjoint_filter]; intro S _ h1 h2; exact h1 h2
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · congr 1
    ext S
    simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
    tauto
  · rw [Finset.mul_sum]
    symm
    apply Finset.sum_nbij' (fun T => insert v T) (fun S => S.erase v)
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, true_or, and_true]
      refine ⟨?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hv
        · exact (Finset.mem_sdiff.mp (hT.1 hw')).1
      · intro a ha b hb hne
        rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hne
        · have hmem := Finset.mem_sdiff.mp (hT.1 hb')
          intro hadj
          exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, Or.inr hadj⟩)
        · have hmem := Finset.mem_sdiff.mp (hT.1 ha')
          intro hadj
          exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, Or.inr (G.adj_symm hadj)⟩)
        · exact hT.2 a ha' b hb' hne
    · intro S hS
      simp only [F, Finset.mem_filter, Finset.mem_powerset] at hS
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro w hw
        have hw' := Finset.mem_erase.mp hw
        refine Finset.mem_sdiff.mpr ⟨hS.1.1 hw'.2, ?_⟩
        intro hc
        rcases (Finset.mem_filter.mp hc).2 with rfl | hadj
        · exact hw'.1 rfl
        · exact hS.1.2 v hS.2 w hw'.2 (Ne.symm hw'.1) hadj
      · intro a ha b hb hne
        exact hS.1.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hne
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      have hvT : v ∉ T := fun h => (Finset.mem_sdiff.mp (hT.1 h)).2 (mem_closedNbhd_self G U hv)
      exact Finset.erase_insert hvT
    · intro S hS
      simp only [F, Finset.mem_filter] at hS
      exact Finset.insert_erase hS.2
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      have hvT : v ∉ T := fun h => (Finset.mem_sdiff.mp (hT.1 h)).2 (mem_closedNbhd_self G U hv)
      rw [Finset.card_insert_of_notMem hvT, pow_succ']

private def deleteEdge {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u))
  symm := ⟨fun _ _ h => ⟨G.adj_symm h.1, fun h' => h.2 (by tauto)⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

private lemma indPoly_delete_edge {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    {u v : V} (hu : u ∈ U) (hv : v ∈ U) (huv : G.Adj u v) (x : ℝ) :
    indPoly (deleteEdge G u v) U x =
      indPoly G U x + x ^ 2 * indPoly G (U \ (closedNbhd G U u ∪ closedNbhd G U v)) x := by
  rw [indPoly_eq_sum_filter, indPoly_eq_sum_filter, indPoly_eq_sum_filter]
  set F' := U.powerset.filter (indSet (deleteEdge G u v))
  have hne : u ≠ v := G.ne_of_adj huv
  have hpart : F' = (F'.filter (fun S => ¬(u ∈ S ∧ v ∈ S))) ∪ (F'.filter (fun S => u ∈ S ∧ v ∈ S)) := by
    ext S; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (F'.filter (fun S => ¬(u ∈ S ∧ v ∈ S))) (F'.filter (fun S => u ∈ S ∧ v ∈ S)) := by
    rw [Finset.disjoint_filter]; intro S _ h1 h2; exact h1 h2
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · congr 1
    ext S
    simp only [F', Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hSU, hI'⟩, hnot⟩
      refine ⟨hSU, fun a ha b hb hab hadj => ?_⟩
      apply hI' a ha b hb hab
      refine ⟨hadj, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnot ⟨ha, hb⟩
      · exact hnot ⟨hb, ha⟩
    · rintro ⟨hSU, hI⟩
      refine ⟨⟨hSU, fun a ha b hb hab hadj => hI a ha b hb hab hadj.1⟩, ?_⟩
      rintro ⟨huS, hvS⟩
      exact hI u huS v hvS hne huv
  · rw [Finset.mul_sum]
    symm
    apply Finset.sum_nbij' (fun T => insert u (insert v T)) (fun S => (S.erase u).erase v)
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      simp only [F', Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self u _, Finset.mem_insert_of_mem (Finset.mem_insert_self v _)⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw1
        · exact hu
        · rcases Finset.mem_insert.mp hw1 with rfl | hw2
          · exact hv
          · exact (Finset.mem_sdiff.mp (hT.1 hw2)).1
      · intro a ha b hb hab hadj
        have check_u : ∀ w ∈ T, ¬ G.Adj u w := fun w hw had => by
          have hm := Finset.mem_sdiff.mp (hT.1 hw)
          exact hm.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm.1, Or.inr had⟩))
        have check_v : ∀ w ∈ T, ¬ G.Adj v w := fun w hw had => by
          have hm := Finset.mem_sdiff.mp (hT.1 hw)
          exact hm.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm.1, Or.inr had⟩))
        rcases Finset.mem_insert.mp ha with rfl | ha1 <;> rcases Finset.mem_insert.mp hb with rfl | hb1
        · exact hab rfl
        · rcases Finset.mem_insert.mp hb1 with rfl | hb2
          · exact hadj.2 (Or.inl ⟨rfl, rfl⟩)
          · exact check_u b hb2 hadj.1
        · rcases Finset.mem_insert.mp ha1 with rfl | ha2
          · exact hadj.2 (Or.inr ⟨rfl, rfl⟩)
          · exact check_u a ha2 (G.adj_symm hadj.1)
        · rcases Finset.mem_insert.mp ha1 with rfl | ha2 <;> rcases Finset.mem_insert.mp hb1 with rfl | hb2
          · exact hab rfl
          · exact check_v b hb2 hadj.1
          · exact check_v a ha2 (G.adj_symm hadj.1)
          · exact hT.2 a ha2 b hb2 hab hadj.1
    · intro S hS
      simp only [F', Finset.mem_filter, Finset.mem_powerset] at hS
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro w hw
        have hw1 := Finset.mem_erase.mp hw
        have hw2 := Finset.mem_erase.mp hw1.2
        refine Finset.mem_sdiff.mpr ⟨hS.1.1 hw2.2, ?_⟩
        intro hc
        rcases Finset.mem_union.mp hc with hcu | hcv
        · rcases (Finset.mem_filter.mp hcu).2 with rfl | hadj
          · exact hw2.1 rfl
          · exact hS.1.2 u hS.2.1 w hw2.2 (Ne.symm hw2.1) ⟨hadj, by
              rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
              · exact hw1.1 rfl
              · exact hne h1⟩
        · rcases (Finset.mem_filter.mp hcv).2 with rfl | hadj
          · exact hw1.1 rfl
          · exact hS.1.2 v hS.2.2 w hw2.2 (Ne.symm hw1.1) ⟨hadj, by
              rintro (⟨h1, _⟩ | ⟨_, rfl⟩)
              · exact hne h1.symm
              · exact hw2.1 rfl⟩
      · intro a ha b hb hab hadj
        have ha' := Finset.mem_erase.mp ha
        have ha'' := Finset.mem_erase.mp ha'.2
        have hb' := Finset.mem_erase.mp hb
        have hb'' := Finset.mem_erase.mp hb'.2
        exact hS.1.2 a ha''.2 b hb''.2 hab ⟨hadj, by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ha''.1 rfl
          · exact ha'.1 rfl⟩
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      have huT : u ∉ T := fun h =>
        (Finset.mem_sdiff.mp (hT.1 h)).2 (Finset.mem_union_left _ (mem_closedNbhd_self G U hu))
      have hvT : v ∉ T := fun h =>
        (Finset.mem_sdiff.mp (hT.1 h)).2 (Finset.mem_union_right _ (mem_closedNbhd_self G U hv))
      have hu_ins : u ∉ insert v T := by simp [hne, huT]
      rw [Finset.erase_insert hu_ins, Finset.erase_insert hvT]
    · intro S hS
      simp only [F', Finset.mem_filter] at hS
      have hv_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨hne.symm, hS.2.2⟩
      rw [Finset.insert_erase hv_er, Finset.insert_erase hS.2.1]
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      have huT : u ∉ T := fun h =>
        (Finset.mem_sdiff.mp (hT.1 h)).2 (Finset.mem_union_left _ (mem_closedNbhd_self G U hu))
      have hvT : v ∉ T := fun h =>
        (Finset.mem_sdiff.mp (hT.1 h)).2 (Finset.mem_union_right _ (mem_closedNbhd_self G U hv))
      have hu_ins : u ∉ insert v T := by simp [hne, huT]
      rw [Finset.card_insert_of_notMem hu_ins, Finset.card_insert_of_notMem hvT]
      ring

private lemma indPoly_congr_bij {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (U₁ : Finset V) (U₂ : Finset W)
    (f : V → W) (hf_mem : ∀ v ∈ U₁, f v ∈ U₂)
    (hf_inj : Set.InjOn f U₁)
    (hf_surj : ∀ w ∈ U₂, ∃ v ∈ U₁, f v = w)
    (hf_adj : ∀ u ∈ U₁, ∀ v ∈ U₁, G.Adj u v ↔ H.Adj (f u) (f v)) (x : ℝ) :
    indPoly G U₁ x = indPoly H U₂ x := by
  rw [indPoly_eq_sum_filter, indPoly_eq_sum_filter]
  apply Finset.sum_nbij (fun S => S.image f)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    refine ⟨?_, ?_⟩
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      exact hf_mem v (hS.1 hv)
    · intro a ha b hb hab hadj
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h => hab (by rw [h])
      exact hS.2 u hu v hv huv ((hf_adj u (hS.1 hu) v (hS.1 hv)).mpr hadj)
  · intro S₁ hS₁ S₂ hS₂ hEq
    dsimp only at hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
    ext v
    constructor
    · intro hv
      have : f v ∈ S₂.image f := by rw [← hEq]; exact Finset.mem_image_of_mem f hv
      rcases Finset.mem_image.mp this with ⟨u, hu, hfu⟩
      rw [← hf_inj (hS₂.1 hu) (hS₁.1 hv) hfu]; exact hu
    · intro hv
      have : f v ∈ S₁.image f := by rw [hEq]; exact Finset.mem_image_of_mem f hv
      rcases Finset.mem_image.mp this with ⟨u, hu, hfu⟩
      rw [← hf_inj (hS₁.1 hu) (hS₂.1 hv) hfu]; exact hu
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT
    refine ⟨U₁.filter (fun v => f v ∈ T), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.filter_subset _ U₁, fun a ha b hb hab hadj => ?_⟩
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have hne : f a ≠ f b := fun h => hab (hf_inj ha'.1 hb'.1 h)
      exact hT.2 (f a) ha'.2 (f b) hb'.2 hne ((hf_adj a ha'.1 b hb'.1).mp hadj)
    · ext w
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨_, hfv⟩, rfl⟩; exact hfv
      · intro hw
        rcases hf_surj w (hT.1 hw) with ⟨v, hv, rfl⟩
        exact ⟨v, ⟨hv, hw⟩, rfl⟩
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    rw [Finset.card_image_of_injOn (hf_inj.mono hS.1)]

private lemma exists_greatest_root_of_root {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) {r0 : ℝ} (hr0 : indPoly G U r0 = 0) :
    ∃ r : ℝ, IsGreatest {x : ℝ | indPoly G U x = 0} r ∧ r0 ≤ r ∧ r < 0 ∧
      ∀ x : ℝ, r < x → 0 < indPoly G U x := by
  set P := indPolyP G U
  have hP0 : P ≠ 0 := indPolyP_ne_zero G U
  set R := P.roots.toFinset
  have hr0_mem : r0 ∈ R := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot, eval_indPolyP]
    exact hr0
  have hR_ne : R.Nonempty := ⟨r0, hr0_mem⟩
  refine ⟨R.max' hR_ne, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · have hm := Finset.max'_mem R hR_ne
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot, eval_indPolyP] at hm
      exact hm
    · intro x hx
      apply Finset.le_max'
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot, eval_indPolyP]
      exact hx
  · exact Finset.le_max' R r0 hr0_mem
  · by_contra hge
    push Not at hge
    have hpos := indPoly_pos_of_nonneg G U hge
    have hm := Finset.max'_mem R hR_ne
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot, eval_indPolyP] at hm
    linarith
  · intro x hx
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hxmem : x ∈ R := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot, eval_indPolyP]
        exact heq
      have := Finset.le_max' R x hxmem
      linarith
    · have hx_lt0 : x < 0 := by
        by_contra hge
        push Not at hge
        have := indPoly_pos_of_nonneg G U hge
        linarith
      have h0 : (0 : ℝ) ∈ Set.Icc (indPoly G U x) (indPoly G U 0) := by
        rw [indPoly_zero]
        exact ⟨le_of_lt hlt, by norm_num⟩
      have hivt := intermediate_value_Icc (le_of_lt hx_lt0) (continuous_indPoly G U).continuousOn h0
      rcases hivt with ⟨y, hy, hy0⟩
      have hymem : y ∈ R := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot, eval_indPolyP]
        exact hy0
      have := Finset.le_max' R y hymem
      linarith [hy.1]

-- Theorem 2.2 (vertex part) + existence of greatest real root
private lemma indPoly_root_and_mono {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ n : ℕ, ∀ U : Finset V, U.card = n →
      (U.Nonempty → ∃ r : ℝ, IsGreatest {x : ℝ | indPoly G U x = 0} r ∧ (-1 : ℝ) ≤ r ∧ r < 0 ∧
        ∀ x : ℝ, r < x → 0 < indPoly G U x) ∧
      (∀ U' : Finset V, U' ⊆ U →
        ∀ x : ℝ, (∀ r, IsGreatest {y : ℝ | indPoly G U y = 0} r → r ≤ x) → x ≤ 0 →
          indPoly G U x ≤ indPoly G U' x ∧
            (U' ⊂ U → (∀ r, IsGreatest {y : ℝ | indPoly G U y = 0} r → r < x) → x < 0 →
              indPoly G U x < indPoly G U' x)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hU
    by_cases hne : U.Nonempty
    · have hver : ∀ v ∈ U,
          (∃ r : ℝ, IsGreatest {x : ℝ | indPoly G U x = 0} r ∧ (-1 : ℝ) ≤ r ∧ r < 0 ∧
            ∀ x : ℝ, r < x → 0 < indPoly G U x) ∧
          (∀ x : ℝ, (∀ r, IsGreatest {y : ℝ | indPoly G U y = 0} r → r ≤ x) → x ≤ 0 →
            indPoly G U x ≤ indPoly G (U.erase v) x ∧
              ((∀ r, IsGreatest {y : ℝ | indPoly G U y = 0} r → r < x) → x < 0 →
                indPoly G U x < indPoly G (U.erase v) x)) ∧
          (∀ rU, IsGreatest {y : ℝ | indPoly G U y = 0} rU →
            ∀ r1, IsGreatest {y : ℝ | indPoly G (U.erase v) y = 0} r1 → r1 ≤ rU) := by
        intro v hv
        have her_card : (U.erase v).card < n := by
          rw [Finset.card_erase_of_mem hv, ← hU]
          exact Nat.sub_lt (Finset.card_pos.mpr ⟨v, hv⟩) Nat.zero_lt_one
        have ih_er := ih (U.erase v).card her_card (U.erase v) rfl
        have hsub_nb : U \ closedNbhd G U v ⊆ U.erase v := by
          intro w hw
          have h1 := Finset.mem_sdiff.mp hw
          exact Finset.mem_erase.mpr ⟨fun h => h1.2 (by rw [h]; exact mem_closedNbhd_self G U hv), h1.1⟩
        by_cases her_ne : (U.erase v).Nonempty
        · rcases ih_er.1 her_ne with ⟨r1, hr1_gr, hr1_ge, hr1_lt, hr1_pos⟩
          have hnb_pos_on : ∀ x : ℝ, r1 ≤ x → x ≤ 0 → 0 ≤ indPoly G (U \ closedNbhd G U v) x ∧
              (r1 < x → 0 < indPoly G (U \ closedNbhd G U v) x) := by
            intro x hx1 hx0
            have hle := (ih_er.2 (U \ closedNbhd G U v) hsub_nb x (fun r hr => by
              have : r = r1 := hr.unique hr1_gr; linarith) hx0).1
            have her_nonneg : 0 ≤ indPoly G (U.erase v) x := by
              rcases eq_or_lt_of_le hx1 with rfl | hlt
              · exact le_of_eq hr1_gr.1.symm
              · exact le_of_lt (hr1_pos x hlt)
            refine ⟨by linarith, fun hlt => ?_⟩
            have := hr1_pos x hlt
            linarith
          have hUr1_le : indPoly G U r1 ≤ 0 := by
            rw [indPoly_erase_vertex G U hv r1, hr1_gr.1, zero_add]
            have hnb0 := (hnb_pos_on r1 le_rfl (le_of_lt hr1_lt)).1
            nlinarith
          have hroot0 : ∃ r0 ∈ Set.Icc r1 0, indPoly G U r0 = 0 := by
            have h0mem : (0 : ℝ) ∈ Set.Icc (indPoly G U r1) (indPoly G U 0) := by
              rw [indPoly_zero]; exact ⟨hUr1_le, by norm_num⟩
            exact intermediate_value_Icc (le_of_lt hr1_lt) (continuous_indPoly G U).continuousOn h0mem
          rcases hroot0 with ⟨r0, hr0_Icc, hr0_eq⟩
          rcases exists_greatest_root_of_root G U hr0_eq with ⟨rU, hrU_gr, hr0_le, hrU_lt, hrU_pos⟩
          have hr1_le_rU : r1 ≤ rU := le_trans hr0_Icc.1 hr0_le
          refine ⟨⟨rU, hrU_gr, le_trans hr1_ge hr1_le_rU, hrU_lt, hrU_pos⟩, ?_, ?_⟩
          · intro x hxU hx0
            have hrU_le_x : rU ≤ x := hxU rU hrU_gr
            have hr1_le_x : r1 ≤ x := le_trans hr1_le_rU hrU_le_x
            have hnb_nn : 0 ≤ indPoly G (U \ closedNbhd G U v) x := (hnb_pos_on x hr1_le_x hx0).1
            rw [indPoly_erase_vertex G U hv x]
            refine ⟨by nlinarith, fun hxU_lt hx_lt0 => ?_⟩
            have hrU_lt_x : rU < x := hxU_lt rU hrU_gr
            have hr1_lt_x : r1 < x := lt_of_le_of_lt hr1_le_rU hrU_lt_x
            have hnb_pos : 0 < indPoly G (U \ closedNbhd G U v) x := (hnb_pos_on x hr1_le_x hx0).2 hr1_lt_x
            nlinarith
          · intro rU' hrU' r1' hr1'
            rw [hrU'.unique hrU_gr, hr1'.unique hr1_gr]
            exact hr1_le_rU
        · have hUv : U = {v} := by
            ext w
            simp only [Finset.mem_singleton]
            constructor
            · intro hw
              by_contra hne'
              exact her_ne ⟨w, Finset.mem_erase.mpr ⟨hne', hw⟩⟩
            · rintro rfl; exact hv
          rw [hUv]
          have hroot : indPoly G {v} (-1) = 0 := by rw [indPoly_singleton]; norm_num
          rcases exists_greatest_root_of_root G {v} hroot with ⟨rU, hrU_gr, hr0_le, hrU_lt, hrU_pos⟩
          refine ⟨⟨rU, hrU_gr, hr0_le, hrU_lt, hrU_pos⟩, ?_, ?_⟩
          · intro x _ hx0
            rw [Finset.erase_singleton, indPoly_singleton, indPoly_empty]
            exact ⟨by linarith, fun _ hxlt => by linarith⟩
          · intro _ _ r1' hr1'
            have h1 : indPoly G (({v} : Finset V).erase v) r1' = 0 := hr1'.1
            rw [Finset.erase_singleton, indPoly_empty] at h1
            norm_num at h1
      rcases hne with ⟨v0, hv0⟩
      rcases (hver v0 hv0).1 with ⟨rU, hrU_gr, hrU_ge, hrU_lt, hrU_pos⟩
      refine ⟨fun _ => ⟨rU, hrU_gr, hrU_ge, hrU_lt, hrU_pos⟩, ?_⟩
      intro U' hU' x hxU hx0
      by_cases hEq : U' = U
      · subst hEq
        exact ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
      · have hss : U' ⊂ U := ssubset_iff_subset_ne.mpr ⟨hU', hEq⟩
        rcases Finset.exists_of_ssubset hss with ⟨v, hvU, hvU'⟩
        have hU'_er : U' ⊆ U.erase v := Finset.subset_erase.mpr ⟨hU', hvU'⟩
        have hstep := (hver v hvU).2.1 x hxU hx0
        have her_card : (U.erase v).card < n := by
          rw [Finset.card_erase_of_mem hvU, ← hU]
          exact Nat.sub_lt (Finset.card_pos.mpr ⟨v, hvU⟩) Nat.zero_lt_one
        have ih_er := ih (U.erase v).card her_card (U.erase v) rfl
        have hx_er : ∀ r, IsGreatest {y : ℝ | indPoly G (U.erase v) y = 0} r → r ≤ x := by
          intro r hr
          exact le_trans ((hver v hvU).2.2 rU hrU_gr r hr) (hxU rU hrU_gr)
        have hstep2 := (ih_er.2 U' hU'_er x hx_er hx0).1
        refine ⟨le_trans hstep.1 hstep2, fun _ hxU_lt hx_lt0 => ?_⟩
        exact lt_of_lt_of_le (hstep.2 hxU_lt hx_lt0) hstep2
    · have hUe : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hUe
      refine ⟨fun h => absurd h (by simp), ?_⟩
      intro U' hU' x _ _
      have hU'e : U' = ∅ := Finset.subset_empty.mp hU'
      subst hU'e
      exact ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩

private lemma indPoly_has_greatest_root {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (hne : U.Nonempty) :
    ∃ r : ℝ, IsGreatest {x : ℝ | indPoly G U x = 0} r ∧ (-1 : ℝ) ≤ r ∧ r < 0 ∧
      ∀ x : ℝ, r < x → 0 < indPoly G U x :=
  (indPoly_root_and_mono G U.card U rfl).1 hne

private lemma indPoly_subset_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {U U' : Finset V} (hsub : U' ⊆ U) {r x : ℝ}
    (hr : IsGreatest {y : ℝ | indPoly G U y = 0} r) (hrx : r ≤ x) (hx0 : x ≤ 0) :
    indPoly G U x ≤ indPoly G U' x :=
  ((indPoly_root_and_mono G U.card U rfl).2 U' hsub x (fun r' hr' => by rw [hr'.unique hr]; exact hrx) hx0).1

private lemma indPoly_ssubset_lt {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {U U' : Finset V} (hsub : U' ⊂ U) {r x : ℝ}
    (hr : IsGreatest {y : ℝ | indPoly G U y = 0} r) (hrx : r < x) (hx0 : x < 0) :
    indPoly G U x < indPoly G U' x :=
  ((indPoly_root_and_mono G U.card U rfl).2 U' hsub.subset x
    (fun r' hr' => by rw [hr'.unique hr]; exact le_of_lt hrx) (le_of_lt hx0)).2
    hsub (fun r' hr' => by rw [hr'.unique hr]; exact hrx) hx0

private lemma indPoly_pos_on_Ioo {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) {r x : ℝ} (hr : IsGreatest {y : ℝ | indPoly G U y = 0} r) (hrx : r < x) :
    0 < indPoly G U x := by
  by_cases hne : U.Nonempty
  · rcases indPoly_has_greatest_root G U hne with ⟨r', hr', _, _, hpos⟩
    rw [hr.unique hr'] at hrx
    exact hpos x hrx
  · have hUe : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hUe
    rw [indPoly_empty]; norm_num

private lemma indPoly_nonneg_on_Ici {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) {r x : ℝ} (hr : IsGreatest {y : ℝ | indPoly G U y = 0} r) (hrx : r ≤ x) :
    0 ≤ indPoly G U x := by
  rcases eq_or_lt_of_le hrx with rfl | hlt
  · exact le_of_eq hr.1.symm
  · exact le_of_lt (indPoly_pos_on_Ioo G U hr hlt)

-- Edge-deletion monotonicity (Theorem 2.2 edge part)
private lemma indPoly_delete_edge_le {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    {u v : V} (hu : u ∈ U) (hv : v ∈ U) (huv : G.Adj u v)
    {r x : ℝ} (hr : IsGreatest {y : ℝ | indPoly G U y = 0} r) (hrx : r ≤ x) (hx0 : x ≤ 0) :
    indPoly G U x ≤ indPoly (deleteEdge G u v) U x ∧
      (r < x → x < 0 → indPoly G U x < indPoly (deleteEdge G u v) U x) := by
  rw [indPoly_delete_edge G U hu hv huv x]
  have hsub : U \ (closedNbhd G U u ∪ closedNbhd G U v) ⊆ U := Finset.sdiff_subset
  have hle : indPoly G U x ≤ indPoly G (U \ (closedNbhd G U u ∪ closedNbhd G U v)) x :=
    indPoly_subset_le G hsub hr hrx hx0
  have hnn : 0 ≤ indPoly G U x := indPoly_nonneg_on_Ici G U hr hrx
  refine ⟨by nlinarith, fun hlt hxlt => ?_⟩
  have hpos : 0 < indPoly G U x := indPoly_pos_on_Ioo G U hr hlt
  have hsq : 0 < x ^ 2 := sq_pos_of_neg hxlt
  nlinarith

-- Ordering predicates matching Target.lean
private def indLe (f g : ℝ → ℝ) : Prop :=
  ∃ r : ℝ, IsGreatest {x : ℝ | g x = 0} r ∧ ∀ x ∈ Set.Icc r 0, g x ≤ f x

private def indLt (f g : ℝ → ℝ) : Prop :=
  ∃ r : ℝ, IsGreatest {x : ℝ | g x = 0} r ∧
    (∀ x ∈ Set.Icc r 0, g x ≤ f x) ∧ (∀ x ∈ Set.Ioo r 0, g x < f x)

private lemma indLt_imp_indLe {f g : ℝ → ℝ} (h : indLt f g) : indLe f g := by
  rcases h with ⟨r, hr, hle, _⟩
  exact ⟨r, hr, hle⟩

private lemma indLt_imp_ne {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    (hne : U.Nonempty) {f : ℝ → ℝ} (h : indLt f (indPoly G U)) :
    ¬ (∀ x : ℝ, indPoly G U x = f x) := by
  rcases h with ⟨r, hr, _, hlt⟩
  rcases indPoly_has_greatest_root G U hne with ⟨r', hr', _, hr'_neg, _⟩
  rw [hr.unique hr'] at hlt
  intro heq
  have hm : r' / 2 ∈ Set.Ioo r' 0 := ⟨by linarith, by linarith⟩
  have := hlt (r' / 2) hm
  linarith [heq (r' / 2)]

private lemma indLe_refl_graph {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    (hne : U.Nonempty) : indLe (indPoly G U) (indPoly G U) := by
  rcases indPoly_has_greatest_root G U hne with ⟨r, hr, _, _, _⟩
  exact ⟨r, hr, fun _ _ => le_rfl⟩

private lemma root_le_of_indLe {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (U₁ : Finset V) (H : SimpleGraph W) (U₂ : Finset W)
    {r₁ r₂ : ℝ} (hr₁ : IsGreatest {x : ℝ | indPoly G U₁ x = 0} r₁)
    (hr₂ : IsGreatest {x : ℝ | indPoly H U₂ x = 0} r₂)
    (hle : indLe (indPoly G U₁) (indPoly H U₂)) : r₁ ≤ r₂ := by
  rcases hle with ⟨r₂', hr₂', hIcc⟩
  rw [hr₂'.unique hr₂] at hIcc
  by_contra hlt
  push Not at hlt
  have h1_neg : r₁ < 0 := by
    by_contra hge; push Not at hge
    have := indPoly_pos_of_nonneg G U₁ hge
    have h0 : indPoly G U₁ r₁ = 0 := hr₁.1; linarith
  have hr1_mem : r₁ ∈ Set.Icc r₂ 0 := ⟨le_of_lt hlt, le_of_lt h1_neg⟩
  have hle1 := hIcc r₁ hr1_mem
  have hpos2 := indPoly_pos_on_Ioo H U₂ hr₂ hlt
  have h0 : indPoly G U₁ r₁ = 0 := hr₁.1; linarith

private lemma indLe_trans_graph {V₁ V₂ V₃ : Type*} [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (G₁ : SimpleGraph V₁) (U₁ : Finset V₁) (G₂ : SimpleGraph V₂) (U₂ : Finset V₂)
    (G₃ : SimpleGraph V₃) (U₃ : Finset V₃)
    (h12 : indLe (indPoly G₁ U₁) (indPoly G₂ U₂))
    (h23 : indLe (indPoly G₂ U₂) (indPoly G₃ U₃)) :
    indLe (indPoly G₁ U₁) (indPoly G₃ U₃) := by
  rcases h12 with ⟨r₂, hr₂, hle12⟩
  rcases h23 with ⟨r₃, hr₃, hle23⟩
  have hr23 : r₂ ≤ r₃ := root_le_of_indLe G₂ U₂ G₃ U₃ hr₂ hr₃ ⟨r₃, hr₃, hle23⟩
  refine ⟨r₃, hr₃, fun x hx => ?_⟩
  exact le_trans (hle23 x hx) (hle12 x ⟨le_trans hr23 hx.1, hx.2⟩)

private lemma indLe_indLt_trans_graph {V₁ V₂ V₃ : Type*} [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (G₁ : SimpleGraph V₁) (U₁ : Finset V₁) (G₂ : SimpleGraph V₂) (U₂ : Finset V₂)
    (G₃ : SimpleGraph V₃) (U₃ : Finset V₃)
    (h12 : indLe (indPoly G₁ U₁) (indPoly G₂ U₂))
    (h23 : indLt (indPoly G₂ U₂) (indPoly G₃ U₃)) :
    indLt (indPoly G₁ U₁) (indPoly G₃ U₃) := by
  rcases h12 with ⟨r₂, hr₂, hle12⟩
  rcases h23 with ⟨r₃, hr₃, hle23, hlt23⟩
  have hr23 : r₂ ≤ r₃ := root_le_of_indLe G₂ U₂ G₃ U₃ hr₂ hr₃ ⟨r₃, hr₃, hle23⟩
  refine ⟨r₃, hr₃, fun x hx => le_trans (hle23 x hx) (hle12 x ⟨le_trans hr23 hx.1, hx.2⟩), ?_⟩
  intro x hx
  exact lt_of_lt_of_le (hlt23 x hx) (hle12 x ⟨le_trans hr23 (le_of_lt hx.1), le_of_lt hx.2⟩)

private lemma indLt_indLe_trans_graph {V₁ V₂ V₃ : Type*} [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (G₁ : SimpleGraph V₁) (U₁ : Finset V₁) (G₂ : SimpleGraph V₂) (U₂ : Finset V₂)
    (G₃ : SimpleGraph V₃) (U₃ : Finset V₃)
    (h12 : indLt (indPoly G₁ U₁) (indPoly G₂ U₂))
    (h23 : indLe (indPoly G₂ U₂) (indPoly G₃ U₃)) :
    indLt (indPoly G₁ U₁) (indPoly G₃ U₃) := by
  rcases h12 with ⟨r₂, hr₂, hle12, hlt12⟩
  rcases h23 with ⟨r₃, hr₃, hle23⟩
  have hr23 : r₂ ≤ r₃ := root_le_of_indLe G₂ U₂ G₃ U₃ hr₂ hr₃ ⟨r₃, hr₃, hle23⟩
  refine ⟨r₃, hr₃, fun x hx => le_trans (hle23 x hx) (hle12 x ⟨le_trans hr23 hx.1, hx.2⟩), ?_⟩
  intro x hx
  exact lt_of_le_of_lt (hle23 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩) (hlt12 x ⟨lt_of_le_of_lt hr23 hx.1, hx.2⟩)


-- Subgraph monotonicity for edge deletion (general H ≤ G on same U)
private lemma indPoly_le_of_edge_sub {V : Type*} [DecidableEq V] (G H : SimpleGraph V) (U : Finset V)
    (hsub : ∀ u ∈ U, ∀ v ∈ U, H.Adj u v → G.Adj u v) :
    ∀ k : ℕ, ((U ×ˢ U).filter (fun e => G.Adj e.1 e.2 ∧ ¬ H.Adj e.1 e.2)).card = k →
      (U.Nonempty → indLe (indPoly H U) (indPoly G U) ∧
        (0 < k → indLt (indPoly H U) (indPoly G U))) := by
  intro k
  induction k using Nat.strong_induction_on generalizing G with
  | h k ih =>
    intro hk hne
    by_cases hk0 : k = 0
    · subst hk0
      have heq : ∀ x : ℝ, indPoly G U x = indPoly H U x := by
        intro x
        apply indPoly_congr_bij G H U U id (fun _ hv => hv) (Set.injOn_id _)
          (fun w hw => ⟨w, hw, rfl⟩)
        intro u hu v hv
        constructor
        · intro hadj
          by_contra hnh
          have hmem : (u, v) ∈ (U ×ˢ U).filter (fun e => G.Adj e.1 e.2 ∧ ¬ H.Adj e.1 e.2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hadj, hnh⟩
          have hpos := Finset.card_pos.mpr ⟨(u, v), hmem⟩
          omega
        · exact hsub u hu v hv
      rcases indPoly_has_greatest_root G U hne with ⟨r, hr, _, _, _⟩
      exact ⟨⟨r, hr, fun x _ => le_of_eq (heq x)⟩, fun h => absurd h (lt_irrefl 0)⟩
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hex : ((U ×ˢ U).filter (fun e => G.Adj e.1 e.2 ∧ ¬ H.Adj e.1 e.2)).Nonempty :=
        Finset.card_pos.mp (by omega)
      rcases hex with ⟨⟨u, v⟩, huv_mem⟩
      have huv_f := Finset.mem_filter.mp huv_mem
      have hu : u ∈ U := (Finset.mem_product.mp huv_f.1).1
      have hv : v ∈ U := (Finset.mem_product.mp huv_f.1).2
      have huvG : G.Adj u v := huv_f.2.1
      have huvNH : ¬ H.Adj u v := huv_f.2.2
      set G' := deleteEdge G u v
      have hsub' : ∀ a ∈ U, ∀ b ∈ U, H.Adj a b → G'.Adj a b := by
        intro a ha b hb hab
        refine ⟨hsub a ha b hb hab, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact huvNH hab
        · exact huvNH (H.adj_symm hab)
      have hss : (U ×ˢ U).filter (fun e => G'.Adj e.1 e.2 ∧ ¬ H.Adj e.1 e.2) ⊂
          (U ×ˢ U).filter (fun e => G.Adj e.1 e.2 ∧ ¬ H.Adj e.1 e.2) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(u, v), huv_mem, ?_⟩
          simp [G', deleteEdge]
        · intro e he
          have hf := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨hf.1, hf.2.1.1, hf.2.2⟩
      have hlt_card : ((U ×ˢ U).filter (fun e => G'.Adj e.1 e.2 ∧ ¬ H.Adj e.1 e.2)).card < k := by
        rw [← hk]; exact Finset.card_lt_card hss
      have ih' := (ih _ hlt_card G' hsub' rfl hne).1
      rcases indPoly_has_greatest_root G U hne with ⟨r, hr, _, _, _⟩
      have hstep : indLt (indPoly G' U) (indPoly G U) := by
        refine ⟨r, hr, ?_, ?_⟩
        · intro x hx
          exact (indPoly_delete_edge_le G U hu hv huvG hr hx.1 hx.2).1
        · intro x hx
          exact (indPoly_delete_edge_le G U hu hv huvG hr (le_of_lt hx.1) (le_of_lt hx.2)).2 hx.1 hx.2
      have hres := indLe_indLt_trans_graph H U G' U G U ih' hstep
      exact ⟨indLt_imp_indLe hres, fun _ => hres⟩

-- General subgraph embedding: H on U_H embeds into G on U_G via injective f
private lemma indLe_of_embedding {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (U_H : Finset V) (G : SimpleGraph W) (U_G : Finset W)
    (hne_G : U_G.Nonempty)
    (f : V → W) (hf_mem : ∀ v ∈ U_H, f v ∈ U_G) (hf_inj : Set.InjOn f U_H)
    (hf_adj : ∀ u ∈ U_H, ∀ v ∈ U_H, H.Adj u v → G.Adj (f u) (f v)) :
    indLe (indPoly H U_H) (indPoly G U_G) ∧
      ((U_H.image f ⊂ U_G ∨ ∃ u ∈ U_H, ∃ v ∈ U_H, G.Adj (f u) (f v) ∧ ¬ H.Adj u v) →
        indLt (indPoly H U_H) (indPoly G U_G)) := by
  set U' := U_H.image f
  have hU'_sub : U' ⊆ U_G := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    exact hf_mem v hv
  -- Define H' on W as the pushforward of H along f
  let H' : SimpleGraph W := {
    Adj := fun a b => ∃ u ∈ U_H, ∃ v ∈ U_H, f u = a ∧ f v = b ∧ H.Adj u v
    symm := ⟨fun _ _ ⟨u, hu, v, hv, hfu, hfv, hadj⟩ => ⟨v, hv, u, hu, hfv, hfu, H.adj_symm hadj⟩⟩
    loopless := ⟨fun _ ⟨u, hu, v, hv, hfu, hfv, hadj⟩ => by
      have : u = v := hf_inj hu hv (hfu.trans hfv.symm)
      subst this; exact H.loopless.irrefl u hadj⟩
  }
  have hHeq : ∀ x : ℝ, indPoly H U_H x = indPoly H' U' x := by
    intro x
    apply indPoly_congr_bij H H' U_H U' f (fun v hv => Finset.mem_image_of_mem f hv) hf_inj
      (fun w hw => by rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩)
    intro u hu v hv
    constructor
    · intro hadj; exact ⟨u, hu, v, hv, rfl, rfl, hadj⟩
    · rintro ⟨u', hu', v', hv', hfu, hfv, hadj⟩
      rw [← hf_inj hu' hu hfu, ← hf_inj hv' hv hfv]; exact hadj
  have hH'_sub_G : ∀ a ∈ U', ∀ b ∈ U', H'.Adj a b → G.Adj a b := by
    rintro a _ b _ ⟨u, hu, v, hv, rfl, rfl, hadj⟩
    exact hf_adj u hu v hv hadj
  by_cases hU'_ne : U'.Nonempty
  · have h_edge := indPoly_le_of_edge_sub G H' U' hH'_sub_G _ rfl hU'_ne
    rcases indPoly_has_greatest_root G U_G hne_G with ⟨rG, hrG, _, _, _⟩
    have h_vert : indLe (indPoly G U') (indPoly G U_G) :=
      ⟨rG, hrG, fun x hx => indPoly_subset_le G hU'_sub hrG hx.1 hx.2⟩
    have h_comb : indLe (indPoly H' U') (indPoly G U_G) :=
      indLe_trans_graph H' U' G U' G U_G h_edge.1 h_vert
    have h_le : indLe (indPoly H U_H) (indPoly G U_G) := by
      rcases h_comb with ⟨r, hr, hle⟩
      exact ⟨r, hr, fun x hx => by rw [hHeq x]; exact hle x hx⟩
    refine ⟨h_le, ?_⟩
    rintro (hss | ⟨u, hu, v, hv, hadjG, hnh⟩)
    · have h_vlt : indLt (indPoly G U') (indPoly G U_G) :=
        ⟨rG, hrG, fun x hx => indPoly_subset_le G hU'_sub hrG hx.1 hx.2,
          fun x hx => indPoly_ssubset_lt G hss hrG hx.1 hx.2⟩
      have h_clt := indLe_indLt_trans_graph H' U' G U' G U_G h_edge.1 h_vlt
      rcases h_clt with ⟨r, hr, hle, hlt⟩
      exact ⟨r, hr, fun x hx => by rw [hHeq x]; exact hle x hx, fun x hx => by rw [hHeq x]; exact hlt x hx⟩
    · have hpos : 0 < ((U' ×ˢ U').filter (fun e => G.Adj e.1 e.2 ∧ ¬ H'.Adj e.1 e.2)).card := by
        apply Finset.card_pos.mpr
        refine ⟨(f u, f v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem f hu, Finset.mem_image_of_mem f hv⟩, hadjG, ?_⟩⟩
        rintro ⟨u', hu', v', hv', hfu, hfv, hadjH⟩
        rw [hf_inj hu' hu hfu, hf_inj hv' hv hfv] at hadjH
        exact hnh hadjH
      have h_elt := h_edge.2 (by convert hpos)
      have h_clt := indLt_indLe_trans_graph H' U' G U' G U_G h_elt h_vert
      rcases h_clt with ⟨r, hr, hle, hlt⟩
      exact ⟨r, hr, fun x hx => by rw [hHeq x]; exact hle x hx, fun x hx => by rw [hHeq x]; exact hlt x hx⟩
  · have hU'_e : U' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU'_ne
    have hUH_e : U_H = ∅ := Finset.image_eq_empty.mp hU'_e
    subst hUH_e
    rcases indPoly_has_greatest_root G U_G hne_G with ⟨rG, hrG, _, _, _⟩
    have hss : (∅ : Finset W) ⊂ U_G := Finset.empty_ssubset.mpr hne_G
    have hlt : indLt (indPoly H ∅) (indPoly G U_G) := by
      refine ⟨rG, hrG, ?_, ?_⟩
      · intro x hx
        rw [indPoly_empty, ← indPoly_empty G x]
        exact indPoly_subset_le G (Finset.empty_subset U_G) hrG hx.1 hx.2
      · intro x hx
        rw [indPoly_empty, ← indPoly_empty G x]
        exact indPoly_ssubset_lt G hss hrG hx.1 hx.2
    exact ⟨indLt_imp_indLe hlt, fun _ => hlt⟩

-- Theorem 2.3 (i): Vertex recurrence comparison
private lemma indLe_of_vertex_rec {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (U_H : Finset V) (v : V) (hv : v ∈ U_H)
    (G : SimpleGraph W) (U_G : Finset W) (u : W) (hu : u ∈ U_G)
    (h1 : indLe (indPoly H (U_H.erase v)) (indPoly G (U_G.erase u)))
    (h2 : indLe (indPoly G (U_G \ closedNbhd G U_G u)) (indPoly H (U_H \ closedNbhd H U_H v))) :
    indLe (indPoly H U_H) (indPoly G U_G) := by
  rcases indPoly_has_greatest_root G U_G ⟨u, hu⟩ with ⟨rG, hrG, _, hrG_neg, _⟩
  rcases indPoly_has_greatest_root H U_H ⟨v, hv⟩ with ⟨rH, hrH, _, hrH_neg, _⟩
  rcases h1 with ⟨rG1, hrG1, hle1⟩
  rcases h2 with ⟨rH2, hrH2, hle2⟩
  have hrG1_le : rG1 ≤ rG := root_le_of_indLe G (U_G.erase u) G U_G hrG1 hrG
    ⟨rG, hrG, fun x hx => indPoly_subset_le G (Finset.erase_subset u U_G) hrG hx.1 hx.2⟩
  have hrH2_le_H : rH2 ≤ rH := root_le_of_indLe H (U_H \ closedNbhd H U_H v) H U_H hrH2 hrH
    ⟨rH, hrH, fun x hx => indPoly_subset_le H Finset.sdiff_subset hrH hx.1 hx.2⟩
  have hmax : ∀ x : ℝ, max rG rH2 ≤ x → x ≤ 0 → indPoly G U_G x ≤ indPoly H U_H x := by
    intro x hxm hx0
    rw [indPoly_erase_vertex G U_G hu x, indPoly_erase_vertex H U_H hv x]
    have hx1 : rG1 ≤ x := le_trans hrG1_le (le_trans (le_max_left _ _) hxm)
    have hx2 : rH2 ≤ x := le_trans (le_max_right _ _) hxm
    have ha := hle1 x ⟨hx1, hx0⟩
    have hb := hle2 x ⟨hx2, hx0⟩
    nlinarith
  have hrH2_le_G : rH2 ≤ rG := by
    by_contra hlt
    push Not at hlt
    have hrH_mem : max rG rH2 ≤ rH := max_le (le_trans (le_of_lt hlt) hrH2_le_H) hrH2_le_H
    have hcomp := hmax rH hrH_mem (le_of_lt hrH_neg)
    have hposG := indPoly_pos_on_Ioo G U_G hrG (lt_of_lt_of_le hlt hrH2_le_H)
    have h0H : indPoly H U_H rH = 0 := hrH.1
    linarith
  refine ⟨rG, hrG, fun x hx => hmax x (max_le hx.1 (le_trans hrH2_le_G hx.1)) hx.2⟩

-- Theorem 2.3 (ii) / Theorem 2.4 core: Edge swap comparison
private lemma indLe_of_edge_swap {V : Type*} [DecidableEq V]
    (G G' : SimpleGraph V) (U : Finset V)
    {u v w : V} (hu : u ∈ U) (hv : v ∈ U) (hw : w ∈ U)
    (hvw : G.Adj v w) (huw' : G'.Adj u w)
    (hdel_eq : deleteEdge G v w = deleteEdge G' u w)
    (hsub : indLe (indPoly G (U \ (closedNbhd G U v ∪ closedNbhd G U w)))
                  (indPoly G' (U \ (closedNbhd G' U u ∪ closedNbhd G' U w)))) :
    indLe (indPoly G' U) (indPoly G U) ∧
      (indLt (indPoly G (U \ (closedNbhd G U v ∪ closedNbhd G U w)))
             (indPoly G' (U \ (closedNbhd G' U u ∪ closedNbhd G' U w))) →
        indLt (indPoly G' U) (indPoly G U)) := by
  rcases indPoly_has_greatest_root G U ⟨u, hu⟩ with ⟨rG, hrG, _, hrG_neg, _⟩
  rcases indPoly_has_greatest_root G' U ⟨u, hu⟩ with ⟨rG', hrG', _, hrG'_neg, _⟩
  set S_G := U \ (closedNbhd G U v ∪ closedNbhd G U w)
  set S_G' := U \ (closedNbhd G' U u ∪ closedNbhd G' U w)
  have hdiff : ∀ x : ℝ, indPoly G' U x - indPoly G U x =
      x ^ 2 * (indPoly G S_G x - indPoly G' S_G' x) := by
    intro x
    have h1 := indPoly_delete_edge G U hv hw hvw x
    have h2 := indPoly_delete_edge G' U hu hw huw' x
    rw [hdel_eq] at h1
    linarith
  rcases hsub with ⟨r2, hr2, hle2⟩
  have hr2_le_G' : r2 ≤ rG' := root_le_of_indLe G' S_G' G' U hr2 hrG'
    ⟨rG', hrG', fun x hx => indPoly_subset_le G' Finset.sdiff_subset hrG' hx.1 hx.2⟩
  have hmax : ∀ x : ℝ, max rG r2 ≤ x → x ≤ 0 → indPoly G U x ≤ indPoly G' U x := by
    intro x hxm hx0
    have hd := hdiff x
    have h2 := hle2 x ⟨le_trans (le_max_right _ _) hxm, hx0⟩
    have hsq : 0 ≤ x ^ 2 := sq_nonneg x
    nlinarith
  have hr2_le_G : r2 ≤ rG := by
    by_contra hlt
    push Not at hlt
    have hm : max rG r2 ≤ rG' := max_le (le_trans (le_of_lt hlt) hr2_le_G') hr2_le_G'
    have hcomp := hmax rG' hm (le_of_lt hrG'_neg)
    have hposG := indPoly_pos_on_Ioo G U hrG (lt_of_lt_of_le hlt hr2_le_G')
    have h0G' : indPoly G' U rG' = 0 := hrG'.1
    linarith
  refine ⟨⟨rG, hrG, fun x hx => hmax x (max_le hx.1 (le_trans hr2_le_G hx.1)) hx.2⟩, ?_⟩
  intro hlt_sub
  rcases hlt_sub with ⟨r2', hr2', _, hlt2'⟩
  rw [hr2'.unique hr2] at hlt2'
  refine ⟨rG, hrG, fun x hx => hmax x (max_le hx.1 (le_trans hr2_le_G hx.1)) hx.2, ?_⟩
  intro x hx
  have hd := hdiff x
  have h2 := hlt2' x ⟨lt_of_le_of_lt hr2_le_G hx.1, hx.2⟩
  have hsq : 0 < x ^ 2 := sq_pos_of_neg hx.2
  nlinarith


-- ============================================================================
-- Section 2: Standard graphs (C_n, D_n, U_n), unicyclic structure, Lemma 2.6
-- ============================================================================

private def undirectedRel {n : ℕ} (rel : Fin n → Fin n → Prop) (i j : Fin n) : Prop :=
  rel i j ∨ rel j i

private def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ undirectedRel (fun a b => a.val + 1 = b.val ∨ (a.val + 1 = n ∧ b.val = 0)) i j
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by rcases h with h | h <;> [exact Or.inr h; exact Or.inl h]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def triPathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := undirectedRel (fun a b => a.val + 1 = b.val ∨ (a.val = 0 ∧ b.val = 2)) i j
  symm := ⟨fun _ _ h => by rcases h with h | h <;> [exact Or.inr h; exact Or.inl h]⟩
  loopless := ⟨fun a h => by
    rcases h with (h1 | ⟨h1, h2⟩) | (h1 | ⟨h1, h2⟩) <;> simp_all⟩

private def triLeavesGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := undirectedRel (fun a b => (a.val = 0 ∧ 0 < b.val) ∨ (a.val = 1 ∧ b.val = 2)) i j
  symm := ⟨fun _ _ h => by rcases h with h | h <;> [exact Or.inr h; exact Or.inl h]⟩
  loopless := ⟨fun a h => by
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all⟩

private def hasShapeG {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  ∃ e : Fin n ≃ Fin n, ∀ i j, G.Adj i j ↔ H.Adj (e i) (e j)

private def isUnicyclic {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ ((Finset.univ : Finset (Fin n × Fin n)).filter (fun e => G.Adj e.1 e.2)).card = 2 * n

private lemma dirEdgeCard_eq_sum_deg {n : ℕ} (G : SimpleGraph (Fin n)) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun e => G.Adj e.1 e.2)).card =
      ∑ v : Fin n, G.degree v := by
  have h1 : (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => G.Adj e.1 e.2) =
      (Finset.univ.sigma (fun v : Fin n => G.neighborFinset v)).map
        ⟨fun p => (p.1, p.2), fun a b h => by
          cases a; cases b; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩ := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_sigma, SimpleGraph.mem_neighborFinset]
    constructor
    · intro h; exact ⟨⟨u, v⟩, h, rfl⟩
    · rintro ⟨⟨a, b⟩, h, heq⟩; cases heq; exact h
  rw [h1, Finset.card_map, Finset.card_sigma]
  rfl

private lemma sum_deg_unicyclic {n : ℕ} {G : SimpleGraph (Fin n)} (hG : isUnicyclic G) :
    ∑ v : Fin n, G.degree v = 2 * n := by
  rw [← dirEdgeCard_eq_sum_deg, hG.2]

private lemma degree_pos_of_connected {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hc : G.Connected) (v : Fin n) : 1 ≤ G.degree v := by
  have hne : ∃ w : Fin n, w ≠ v := by
    by_cases hv : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  rcases hne with ⟨w, hw⟩
  rcases (hc v w).some with p
  cases p with
  | nil => exact absurd rfl hw
  | cons hadj _ =>
    exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset G v _).mpr hadj⟩

private lemma exists_deg_ge_three_of_leaf {n : ℕ} {G : SimpleGraph (Fin n)} (hG : isUnicyclic G)
    {u : Fin n} (hu : G.degree u = 1) : ∃ v : Fin n, 3 ≤ G.degree v := by
  by_contra h
  push Not at h
  have hsum := sum_deg_unicyclic hG
  have hle : ∑ v : Fin n, G.degree v < ∑ _v : Fin n, 2 := by
    apply Finset.sum_lt_sum
    · intro v _; have := h v; omega
    · exact ⟨u, Finset.mem_univ u, by omega⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  omega

private lemma two_regular_of_no_leaf {n : ℕ} (hn : 3 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : isUnicyclic G) (hno : ∀ v : Fin n, G.degree v ≠ 1) :
    ∀ v : Fin n, G.degree v = 2 := by
  have hge2 : ∀ v : Fin n, 2 ≤ G.degree v := fun v => by
    have h1 := degree_pos_of_connected (by omega) hG.1 v
    have h2 := hno v
    omega
  have hsum := sum_deg_unicyclic hG
  intro v
  by_contra hne
  have hgt : 2 < G.degree v := by have := hge2 v; omega
  have hlt : ∑ _w : Fin n, 2 < ∑ w : Fin n, G.degree w := by
    apply Finset.sum_lt_sum
    · intro w _; exact hge2 w
    · exact ⟨v, Finset.mem_univ v, hgt⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
  omega

-- Connected 2-regular graph on Fin n (n ≥ 3) is isomorphic to cycleGraph n
private lemma connected_two_regular_iso_cycle {n : ℕ} (hn : 3 ≤ n) {G : SimpleGraph (Fin n)}
    (hc : G.Connected) (hreg : ∀ v : Fin n, G.degree v = 2) :
    hasShapeG G (cycleGraph n) := by
  have hex_other : ∀ u v : Fin n, G.Adj u v → ∃ w : Fin n, G.Adj v w ∧ w ≠ u := by
    intro u v huv
    have hcard : (G.neighborFinset v).card = 2 := hreg v
    have hu_mem : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr (G.adj_symm huv)
    have hpos : 0 < ((G.neighborFinset v).erase u).card := by
      rw [Finset.card_erase_of_mem hu_mem, hcard]; omega
    rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
    exact ⟨w, hw.2, hw.1⟩
  have huniq_other : ∀ u v w₁ w₂ : Fin n, G.Adj v u → G.Adj v w₁ → G.Adj v w₂ →
      w₁ ≠ u → w₂ ≠ u → w₁ = w₂ := by
    intro u v w₁ w₂ hvu hvw₁ hvw₂ h1 h2
    have hcard : (G.neighborFinset v).card = 2 := hreg v
    have hu_m : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr hvu
    have h1_m : w₁ ∈ (G.neighborFinset v).erase u :=
      Finset.mem_erase.mpr ⟨h1, (SimpleGraph.mem_neighborFinset G v w₁).mpr hvw₁⟩
    have h2_m : w₂ ∈ (G.neighborFinset v).erase u :=
      Finset.mem_erase.mpr ⟨h2, (SimpleGraph.mem_neighborFinset G v w₂).mpr hvw₂⟩
    have hc1 : ((G.neighborFinset v).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem hu_m, hcard]
    rcases Finset.card_eq_one.mp hc1 with ⟨z, hz⟩
    rw [hz, Finset.mem_singleton] at h1_m h2_m
    exact h1_m.trans h2_m.symm
  let v0 : Fin n := ⟨0, by omega⟩
  have hv0_nb : (G.neighborFinset v0).Nonempty := Finset.card_pos.mp (by change 0 < G.degree v0; rw [hreg v0]; omega)
  let v1 : Fin n := Classical.choose hv0_nb
  have hv01 : G.Adj v0 v1 := (SimpleGraph.mem_neighborFinset G v0 v1).mp (Classical.choose_spec hv0_nb)
  -- Define walk state (prev, curr) stepping to the unique other neighbor
  let step : {p : Fin n × Fin n // G.Adj p.1 p.2} → {p : Fin n × Fin n // G.Adj p.1 p.2} :=
    fun ⟨⟨a, b⟩, hab⟩ =>
      let w := Classical.choose (hex_other a b hab)
      ⟨⟨b, w⟩, (Classical.choose_spec (hex_other a b hab)).1⟩
  let seq : ℕ → {p : Fin n × Fin n // G.Adj p.1 p.2} :=
    fun k => step^[k] ⟨⟨v0, v1⟩, hv01⟩
  let f : ℕ → Fin n := fun k => (seq k).val.1
  have hseq_succ : ∀ k, seq (k + 1) = step (seq k) := fun k => Function.iterate_succ_apply' step k _
  have hf_succ : ∀ k, (seq k).val.2 = f (k + 1) := by
    intro k
    change (seq k).val.2 = (seq (k + 1)).val.1
    rw [hseq_succ k]
  have hf_adj : ∀ k, G.Adj (f k) (f (k + 1)) := by
    intro k
    rw [← hf_succ k]
    exact (seq k).property
  have hf_ne2 : ∀ k, f (k + 2) ≠ f k := by
    intro k
    have h1 : f (k + 2) = (step (seq k)).val.2 := by
      rw [← hf_succ (k + 1), hseq_succ k]
    rw [h1]
    change (step (seq k)).val.2 ≠ (seq k).val.1
    rcases seq k with ⟨⟨a, b⟩, hab⟩
    exact (Classical.choose_spec (hex_other a b hab)).2
  -- Show f is locally determined forward and backward, hence periodic
  have hstep_inj : Function.Injective step := by
    rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq
    have hb : b₁ = b₂ := congrArg (fun x => x.val.1) heq
    have hw : (step ⟨⟨a₁, b₁⟩, h₁⟩).val.2 = (step ⟨⟨a₂, b₂⟩, h₂⟩).val.2 :=
      congrArg (fun x => x.val.2) heq
    subst hb
    set w := (step ⟨⟨a₁, b₁⟩, h₁⟩).val.2
    have hbw : G.Adj b₁ w := (step ⟨⟨a₁, b₁⟩, h₁⟩).property
    have hwa1 : w ≠ a₁ := (Classical.choose_spec (hex_other a₁ b₁ h₁)).2
    have hwa2 : w ≠ a₂ := by
      rw [hw]; exact (Classical.choose_spec (hex_other a₂ b₁ h₂)).2
    have ha : a₁ = a₂ := huniq_other w b₁ a₁ a₂ hbw (G.adj_symm h₁) (G.adj_symm h₂) hwa1.symm hwa2.symm
    subst ha; rfl
  -- By pigeonhole on finite state space, seq is periodic
  have hex_rep : ∃ m : ℕ, 0 < m ∧ seq m = seq 0 := by
    rcases Finite.exists_ne_map_eq_of_infinite seq with ⟨i, j, hne, hij⟩
    wlog hlt : i < j generalizing i j
    · exact this j i hne.symm hij.symm (by omega)
    refine ⟨j - i, by omega, ?_⟩
    have hiter : step^[i] (seq (j - i)) = step^[i] (seq 0) := by
      change step^[i] (step^[j - i] _) = step^[i] _
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
      exact hij.symm
    exact (hstep_inj.iterate i) hiter
  -- Take least positive m with f m = f 0
  have hex_frep : ∃ m : ℕ, 0 < m ∧ f m = f 0 := by
    rcases hex_rep with ⟨m, hm, hsm⟩
    exact ⟨m, hm, congrArg (fun x => x.val.1) hsm⟩
  let m := Nat.find hex_frep
  have hm_spec := Nat.find_spec hex_frep
  have hm_pos : 0 < m := hm_spec.1
  have hm_eq : f m = f 0 := hm_spec.2
  -- Show f is injective on [0, m)
  have hf_inj : ∀ i < m, ∀ j < m, f i = f j → i = j := by
    intro i hi j hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi heq.symm (Ne.symm hne) (by omega)
    -- Walk backwards from i and j? Even easier: show f (j - i) = f 0!
    -- Wait: if f i = f j and 0 < i < j < m, look at neighbors of f i = f j:
    -- Either f(i+1) = f(j+1) (so seq i = seq j, hence seq(j-i) = seq 0, so f(j-i) = f 0, contradicting minimality of m!)
    -- Or f(i+1) = f(j-1) (since deg = 2!), in which case walk forward/backward to meet!
    have hcase : f (i + 1) = f (j + 1) ∨ f (i + 1) = f (j - 1) := by
      have h1 : G.Adj (f j) (f (i + 1)) := by rw [← heq]; exact hf_adj i
      have h2 : G.Adj (f j) (f (j + 1)) := hf_adj j
      have h3 : G.Adj (f j) (f (j - 1)) := by
        have hj1 : j - 1 + 1 = j := by omega
        have := hf_adj (j - 1)
        rw [hj1] at this
        exact G.adj_symm this
      have hne_jj : f (j + 1) ≠ f (j - 1) := by
        have hj2 : j - 1 + 2 = j + 1 := by omega
        rw [← hj2]; exact hf_ne2 (j - 1)
      by_contra hnot
      push Not at hnot
      exact hne_jj (huniq_other (f (i + 1)) (f j) (f (j + 1)) (f (j - 1)) h1 h2 h3
        (Ne.symm hnot.1) (Ne.symm hnot.2))
    rcases hcase with hfwd | hbwd
    · have hseq_eq : seq i = seq j := by
        apply Subtype.ext
        apply Prod.ext
        · exact heq
        · rw [hf_succ i, hf_succ j]; exact hfwd
      have hseq0 : seq (j - i) = seq 0 := by
        have hiter : step^[i] (seq (j - i)) = step^[i] (seq 0) := by
          change step^[i] (step^[j - i] _) = step^[i] _
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
          exact hseq_eq.symm
        exact (hstep_inj.iterate i) hiter
      have hf0 : f (j - i) = f 0 := congrArg (fun x => x.val.1) hseq0
      have hlt_m : j - i < m := by omega
      exact Nat.find_min hex_frep hlt_m ⟨by omega, hf0⟩
    · -- Reflection case: f (i + k) = f (j - k) for all k ≤ j - i
      have hrefl : ∀ k : ℕ, k ≤ j - i → f (i + k) = f (j - k) := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ihk =>
          intro hk
          match k with
          | 0 => simp [heq]
          | 1 => simp [hbwd]
          | k' + 2 =>
            have hprev1 := ihk (k' + 1) (by omega) (by omega)
            have hprev0 := ihk k' (by omega) (by omega)
            have ha1 : G.Adj (f (i + k' + 1)) (f (i + k')) := G.adj_symm (hf_adj (i + k'))
            have ha2 : G.Adj (f (i + k' + 1)) (f (i + k' + 2)) := hf_adj (i + k' + 1)
            have ha3 : G.Adj (f (i + k' + 1)) (f (j - (k' + 2))) := by
              rw [show i + k' + 1 = i + (k' + 1) by omega, hprev1]
              have hidx : j - (k' + 2) + 1 = j - (k' + 1) := by omega
              have := hf_adj (j - (k' + 2))
              rw [hidx] at this
              exact G.adj_symm this
            have hne1 : f (i + k' + 2) ≠ f (i + k') := hf_ne2 (i + k')
            have hne2 : f (j - (k' + 2)) ≠ f (i + k') := by
              rw [hprev0]
              have hidx : j - (k' + 2) + 2 = j - k' := by omega
              rw [← hidx]
              exact (hf_ne2 (j - (k' + 2))).symm
            exact huniq_other (f (i + k')) (f (i + k' + 1)) (f (i + k' + 2)) (f (j - (k' + 2)))
              ha1 ha2 ha3 hne1 hne2
      -- Look at midpoint of i and j
      set d := j - i
      by_cases heven : d % 2 = 0
      · set t := d / 2
        have h1 := hrefl (t - 1) (by omega)
        have h2 := hrefl (t + 1) (by omega)
        have hidx1 : i + (t - 1) + 2 = i + (t + 1) := by omega
        have hidx2 : j - (t + 1) = i + (t - 1) := by omega
        rw [hidx2] at h2
        rw [← hidx1] at h2
        exact hf_ne2 (i + (t - 1)) h2
      · set t := d / 2
        have h1 := hrefl t (by omega)
        have hidx : j - t = i + t + 1 := by omega
        rw [hidx] at h1
        have ha := hf_adj (i + t)
        rw [← h1] at ha
        exact G.loopless.irrefl (f (i + t)) ha
  -- Also m ≥ 3
  have hm_ge3 : 3 ≤ m := by
    by_contra hlt
    push Not at hlt
    have hm_cases : m = 1 ∨ m = 2 := by omega
    rcases hm_cases with hm1 | hm2
    · have ha := hf_adj 0
      rw [show 0 + 1 = m by omega, hm_eq] at ha
      exact G.loopless.irrefl (f 0) ha
    · have h2 : f 2 = f 0 := by rw [← hm2]; exact hm_eq
      exact hf_ne2 0 h2
  -- Show S = {f 0, ..., f (m-1)} is closed under G.Adj
  let S : Finset (Fin n) := (Finset.range m).image f
  have hS_closed : ∀ u ∈ S, ∀ w : Fin n, G.Adj u w → w ∈ S := by
    intro u hu w huw
    rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : G.Adj (f 0) (f 1) := hf_adj 0
      have h2 : G.Adj (f 0) (f (m - 1)) := by
        rw [← hm_eq]
        have hidx : m - 1 + 1 = m := by omega
        have := hf_adj (m - 1)
        rw [hidx] at this
        exact G.adj_symm this
      have hne12 : f 1 ≠ f (m - 1) := fun h => by
        have := hf_inj 1 (by omega) (m - 1) (by omega) h
        omega
      by_cases hw1 : w = f 1
      · rw [hw1]; exact Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))
      · have hw2 : w = f (m - 1) := huniq_other (f 1) (f 0) w (f (m - 1)) h1 huw h2 hw1 hne12.symm
        rw [hw2]; exact Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))
    · have h1 : G.Adj (f k) (f (k - 1)) := by
        have hidx : k - 1 + 1 = k := by omega
        have := hf_adj (k - 1)
        rw [hidx] at this
        exact G.adj_symm this
      have h2 : G.Adj (f k) (f (k + 1)) := hf_adj k
      have hne12 : f (k + 1) ≠ f (k - 1) := by
        have hidx : k - 1 + 2 = k + 1 := by omega
        rw [← hidx]; exact hf_ne2 (k - 1)
      by_cases hw1 : w = f (k - 1)
      · rw [hw1]; exact Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))
      · have hw2 : w = f (k + 1) := huniq_other (f (k - 1)) (f k) w (f (k + 1)) h1 huw h2 hw1 hne12
        rw [hw2]
        by_cases hkm : k + 1 = m
        · rw [hkm, hm_eq]; exact Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))
        · exact Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))
  -- By connectedness, S = Finset.univ, so m = n
  have hS_univ : ∀ w : Fin n, w ∈ S := by
    intro w
    have h0S : f 0 ∈ S := Finset.mem_image_of_mem f (Finset.mem_range.mpr hm_pos)
    have hwalk : ∀ {a b : Fin n}, G.Walk a b → a ∈ S → b ∈ S := by
      intro a b p
      induction p with
      | nil => intro h; exact h
      | cons hadj _ ihp => intro ha; exact ihp (hS_closed _ ha _ hadj)
    exact hwalk (hc (f 0) w).some h0S
  have hm_eq_n : m = n := by
    have h1 : S.card = m := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range m
      · intro a ha b hb hab
        exact hf_inj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hab
    have h2 : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hS_univ
    rw [h2, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  -- Build equivalence e : Fin n ≃ Fin n with e.symm i = f i
  let g : Fin n → Fin n := fun i => f i.val
  have hg_inj : Function.Injective g := fun i j hij =>
    Fin.ext (hf_inj i.val (by omega) j.val (by omega) hij)
  let e_inv : Fin n ≃ Fin n := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨e_inv.symm, ?_⟩
  intro a b
  set i := e_inv.symm a
  set j := e_inv.symm b
  have ha : a = f i.val := by
    have := e_inv.apply_symm_apply a
    exact this.symm
  have hb : b = f j.val := by
    have := e_inv.apply_symm_apply b
    exact this.symm
  rw [ha, hb]
  -- Now show G.Adj (f i.val) (f j.val) ↔ (cycleGraph n).Adj i j
  have hfwd : ∀ p q : Fin n, (cycleGraph n).Adj p q → G.Adj (f p.val) (f q.val) := by
    intro p q h
    rcases h.2 with ((h1 | ⟨h1, h2⟩) | (h1 | ⟨h1, h2⟩))
    · rw [← h1]; exact hf_adj p.val
    · have : p.val + 1 = m := by omega
      have ha' := hf_adj p.val
      rw [this, hm_eq] at ha'
      rw [h2]; exact ha'
    · rw [← h1]; exact G.adj_symm (hf_adj q.val)
    · have : q.val + 1 = m := by omega
      have ha' := hf_adj q.val
      rw [this, hm_eq] at ha'
      rw [h2]; exact G.adj_symm ha'
  constructor
  · intro hadj
    -- Since deg_G(f i) = 2 and the two cycle neighbors of i are already adjacent to f i in G!
    let i_next : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    let i_prev : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    have hc_next : (cycleGraph n).Adj i i_next := by
      refine ⟨fun h => ?_, ?_⟩
      · have hv := congrArg Fin.val h; simp only [i_next] at hv
        by_cases hlast : i.val + 1 = n
        · simp [hlast] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < n)] at hv; omega
      · by_cases hlast : i.val + 1 = n
        · left; right; exact ⟨hlast, by simp [i_next, hlast]⟩
        · left; left; simp [i_next, Nat.mod_eq_of_lt (by omega : i.val + 1 < n)]
    have hc_prev : (cycleGraph n).Adj i i_prev := by
      refine ⟨fun h => ?_, ?_⟩
      · have hv := congrArg Fin.val h; simp only [i_prev] at hv
        by_cases hfirst : i.val = 0
        · simp [hfirst, Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hv; omega
        · rw [show i.val + n - 1 = n + (i.val - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega : i.val - 1 < n)] at hv; omega
      · by_cases hfirst : i.val = 0
        · right; right; exact ⟨by simp [i_prev, hfirst]; omega, hfirst⟩
        · right; left
          change (i.val + n - 1) % n + 1 = i.val
          rw [show i.val + n - 1 = n + (i.val - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega : i.val - 1 < n)]
          omega
    have hne_np : f i_next.val ≠ f i_prev.val := by
      intro h
      have hij' : i_next = i_prev := hg_inj h
      have hval := congrArg Fin.val hij'
      simp only [i_next, i_prev] at hval
      by_cases h0 : i.val = 0
      · simp [h0, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hval; omega
      · by_cases hlast : i.val + 1 = n
        · simp [hlast, show i.val + n - 1 = n + (n - 2) by omega,
            Nat.mod_eq_of_lt (by omega : n - 2 < n)] at hval; omega
        · simp [Nat.mod_eq_of_lt (by omega : i.val + 1 < n),
            show i.val + n - 1 = n + (i.val - 1) by omega,
            Nat.mod_eq_of_lt (by omega : i.val - 1 < n)] at hval; omega
    by_cases hj1 : j = i_next
    · rw [hj1]; exact hc_next
    · have hj2 : f j.val = f i_prev.val :=
        huniq_other (f i_next.val) (f i.val) (f j.val) (f i_prev.val)
          (hfwd i i_next hc_next) hadj (hfwd i i_prev hc_prev) (fun h => hj1 (hg_inj h)) hne_np.symm
      have : j = i_prev := hg_inj hj2
      rw [this]; exact hc_prev
  · exact hfwd i j

private lemma hasShapeG_triLeaves_of_adj {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (v a b : Fin n) (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (hG_adj : ∀ x y : Fin n, G.Adj x y ↔
      (x = v ∧ y ≠ v) ∨ (y = v ∧ x ≠ v) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
    hasShapeG G (triLeavesGraph n) := by
  classical
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  have h01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  have h02 : f0 ≠ f2 := by simp [f0, f2, Fin.ext_iff]
  have h12 : f1 ≠ f2 := by simp [f1, f2, Fin.ext_iff]
  let S : Finset (Fin n) := ((Finset.univ.erase v).erase a).erase b
  let T : Finset (Fin n) := ((Finset.univ.erase f0).erase f1).erase f2
  have hS_card : S.card = n - 3 := by
    rw [Finset.card_erase_of_mem (by simp [hvb.symm, hab.symm]),
        Finset.card_erase_of_mem (by simp [hva.symm]),
        Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]; omega
  have hT_card : T.card = n - 3 := by
    rw [Finset.card_erase_of_mem (by simp [h02.symm, h12.symm]),
        Finset.card_erase_of_mem (by simp [h01.symm]),
        Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]; omega
  have hex : Nonempty (S ≃ T) := Fintype.card_eq.mp (by rw [Fintype.card_coe, Fintype.card_coe, hS_card, hT_card])
  obtain ⟨e_rest⟩ := hex
  have hrest_ne : ∀ w : S, (e_rest w).val ≠ f0 ∧ (e_rest w).val ≠ f1 ∧ (e_rest w).val ≠ f2 := by
    intro w
    have hm := (e_rest w).property
    simp only [T, Finset.mem_erase] at hm
    exact ⟨hm.2.2.1, hm.2.1, hm.1⟩
  let toF : Fin n → Fin n := fun x =>
    if hx0 : x = v then f0
    else if hx1 : x = a then f1
    else if hx2 : x = b then f2
    else (e_rest ⟨x, by simp [S, hx0, hx1, hx2]⟩).val
  have htoF_v : toF v = f0 := by simp [toF]
  have htoF_a : toF a = f1 := by simp [toF, hva.symm]
  have htoF_b : toF b = f2 := by simp [toF, hvb.symm, hab.symm]
  have htoF_rest : ∀ x (h1 : x ≠ v) (h2 : x ≠ a) (h3 : x ≠ b),
      toF x = (e_rest ⟨x, by simp [S, h1, h2, h3]⟩).val := by
    intro x h1 h2 h3; simp [toF, h1, h2, h3]
  have htoF_inj : Function.Injective toF := by
    intro x y hxy
    by_cases hxv : x = v
    · rw [hxv, htoF_v] at hxy
      by_cases hyv : y = v; · exact hxv.trans hyv.symm
      by_cases hya : y = a; · rw [hya, htoF_a] at hxy; exact absurd hxy h01
      by_cases hyb : y = b; · rw [hyb, htoF_b] at hxy; exact absurd hxy h02
      rw [htoF_rest y hyv hya hyb] at hxy; exact absurd hxy.symm (hrest_ne _).1
    · by_cases hyv : y = v
      · rw [hyv, htoF_v] at hxy
        by_cases hxa : x = a; · rw [hxa, htoF_a] at hxy; exact absurd hxy h01.symm
        by_cases hxb : x = b; · rw [hxb, htoF_b] at hxy; exact absurd hxy h02.symm
        rw [htoF_rest x hxv hxa hxb] at hxy; exact absurd hxy (hrest_ne _).1
      · by_cases hxa : x = a
        · rw [hxa, htoF_a] at hxy
          by_cases hya : y = a; · exact hxa.trans hya.symm
          by_cases hyb : y = b; · rw [hyb, htoF_b] at hxy; exact absurd hxy h12
          rw [htoF_rest y hyv hya hyb] at hxy; exact absurd hxy.symm (hrest_ne _).2.1
        · by_cases hya : y = a
          · rw [hya, htoF_a] at hxy
            by_cases hxb : x = b; · rw [hxb, htoF_b] at hxy; exact absurd hxy h12.symm
            rw [htoF_rest x hxv hxa hxb] at hxy; exact absurd hxy (hrest_ne _).2.1
          · by_cases hxb : x = b
            · rw [hxb, htoF_b] at hxy
              by_cases hyb : y = b; · exact hxb.trans hyb.symm
              rw [htoF_rest y hyv hya hyb] at hxy; exact absurd hxy.symm (hrest_ne _).2.2
            · by_cases hyb : y = b
              · rw [hyb, htoF_b] at hxy
                rw [htoF_rest x hxv hxa hxb] at hxy; exact absurd hxy (hrest_ne _).2.2
              · rw [htoF_rest x hxv hxa hxb, htoF_rest y hyv hya hyb] at hxy
                exact congrArg Subtype.val (e_rest.injective (Subtype.ext hxy))
  let e : Fin n ≃ Fin n := Equiv.ofBijective toF ((Finite.injective_iff_bijective).mp htoF_inj)
  have he_v : e v = f0 := htoF_v
  have he_a : e a = f1 := htoF_a
  have he_b : e b = f2 := htoF_b
  have he_zero : ∀ w, (e w).val = 0 ↔ w = v := fun w => by
    constructor
    · intro h; exact e.injective (by rw [he_v]; exact Fin.ext h)
    · intro h; rw [h, he_v]
  have he_one : ∀ w, (e w).val = 1 ↔ w = a := fun w => by
    constructor
    · intro h; exact e.injective (by rw [he_a]; exact Fin.ext h)
    · intro h; rw [h, he_a]
  have he_two : ∀ w, (e w).val = 2 ↔ w = b := fun w => by
    constructor
    · intro h; exact e.injective (by rw [he_b]; exact Fin.ext h)
    · intro h; rw [h, he_b]
  have he_pos : ∀ w, 0 < (e w).val ↔ w ≠ v := fun w => by
    have hz := he_zero w
    constructor
    · intro h hEq; rw [← hz] at hEq; omega
    · intro h; by_contra hle; exact h (hz.mp (by omega))
  refine ⟨e, fun x y => ?_⟩
  rw [hG_adj x y]
  change ((x = v ∧ y ≠ v) ∨ (y = v ∧ x ≠ v) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ↔
    (((e x).val = 0 ∧ 0 < (e y).val) ∨ ((e x).val = 1 ∧ (e y).val = 2)) ∨
    (((e y).val = 0 ∧ 0 < (e x).val) ∨ ((e y).val = 1 ∧ (e x).val = 2))
  rw [he_zero x, he_pos y, he_one x, he_two y, he_zero y, he_pos x, he_one y, he_two x]
  tauto


-- ============================================================================
-- Section 3A: Lemma 2.6 (uniqueness of U_n) and G ⪯ U_n (Theorem 2.7 part 2)
-- ============================================================================

private lemma coeff_indPolyP {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) (k : ℕ) :
    (indPolyP G U).coeff k =
      ((U.powerset.filter (fun S => indSet G S ∧ S.card = k)).card : ℝ) := by
  unfold indPolyP
  rw [Polynomial.finsetSum_coeff]
  have h1 : ∀ S ∈ U.powerset,
      Polynomial.coeff (if indSet G S then (Polynomial.X : Polynomial ℝ) ^ S.card else 0) k =
        if indSet G S ∧ S.card = k then (1 : ℝ) else 0 := by
    intro S _
    by_cases hI : indSet G S
    · simp only [hI, ite_true, true_and, Polynomial.coeff_X_pow]
      by_cases hk : k = S.card
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    · simp [hI]
  rw [Finset.sum_congr rfl h1]
  rw [← Finset.sum_filter]
  simp

private lemma indep_count_eq_of_samePoly {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (U₁ : Finset V) (H : SimpleGraph W) (U₂ : Finset W)
    (h : ∀ x : ℝ, indPoly G U₁ x = indPoly H U₂ x) (k : ℕ) :
    (U₁.powerset.filter (fun S => indSet G S ∧ S.card = k)).card =
      (U₂.powerset.filter (fun S => indSet H S ∧ S.card = k)).card := by
  have hp : indPolyP G U₁ = indPolyP H U₂ := by
    apply Polynomial.funext
    intro x
    rw [eval_indPolyP, eval_indPolyP, h x]
  have hc := congrArg (fun P => P.coeff k) hp
  rw [coeff_indPolyP, coeff_indPolyP] at hc
  exact_mod_cast hc

-- Count of independent sets of size n - 2 in triLeavesGraph n (for n ≥ 5) is 2
private lemma triLeaves_indep_count_n_sub_2 {n : ℕ} (hn : 5 ≤ n) :
    ((Finset.univ : Finset (Fin n)).powerset.filter
      (fun S => indSet (triLeavesGraph n) S ∧ S.card = n - 2)).card = 2 := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  let A : Finset (Fin n) := (Finset.univ.erase f0).erase f1
  let B : Finset (Fin n) := (Finset.univ.erase f0).erase f2
  have hAB : A ≠ B := by
    intro heq
    have h2A : f2 ∈ A := by
      simp only [A, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => by have := congrArg Fin.val h; dsimp [f1, f2] at this; omega,
             fun h => by have := congrArg Fin.val h; dsimp [f0, f2] at this; omega⟩
    rw [heq] at h2A
    exact (Finset.mem_erase.mp h2A).1 rfl
  have hset : (Finset.univ : Finset (Fin n)).powerset.filter
      (fun S => indSet (triLeavesGraph n) S ∧ S.card = n - 2) = {A, B} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hI, hcard⟩
      have hf0_not : f0 ∉ S := by
        intro hf0
        have hsub : S ⊆ {f0} := by
          intro w hw
          rw [Finset.mem_singleton]
          by_contra hne
          have hw_pos : 0 < w.val := by
            have : w.val ≠ 0 := fun h => hne (Fin.ext h)
            omega
          exact hI f0 hf0 w hw (Ne.symm hne) (Or.inl (Or.inl ⟨rfl, hw_pos⟩))
        have hle := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at hle
        omega
      have hnot12 : ¬ (f1 ∈ S ∧ f2 ∈ S) := by
        rintro ⟨h1, h2⟩
        exact hI f1 h1 f2 h2 (fun h => by have := congrArg Fin.val h; dsimp [f1, f2] at this; omega)
          (Or.inl (Or.inr ⟨rfl, rfl⟩))
      have hne01 : f1 ≠ f0 := fun h => by have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
      have hne02 : f2 ≠ f0 := fun h => by have := congrArg Fin.val h; dsimp [f0, f2] at this; omega
      have hA_card : A.card = n - 2 := by
        simp only [A, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
      have hB_card : B.card = n - 2 := by
        simp only [B, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne02, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
      by_cases h1 : f1 ∈ S
      · right
        have h2 : f2 ∉ S := fun h => hnot12 ⟨h1, h⟩
        have hsub : S ⊆ B := by
          intro w hw
          simp only [B, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => h2 (h ▸ hw), fun h => hf0_not (h ▸ hw)⟩
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hB_card])
      · left
        have hsub : S ⊆ A := by
          intro w hw
          simp only [A, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => h1 (h ▸ hw), fun h => hf0_not (h ▸ hw)⟩
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hA_card])
    · rintro (rfl | rfl)
      · have hne01 : f1 ≠ f0 := fun h => by have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
        refine ⟨fun a ha b hb _ hadj => ?_, by
          simp only [A, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega⟩
        simp only [A, Finset.mem_erase, Finset.mem_univ, and_true] at ha hb
        rcases hadj with (⟨h0, _⟩ | ⟨h1, _⟩) | (⟨h0, _⟩ | ⟨h1, _⟩)
        · exact ha.2 (Fin.ext h0)
        · exact ha.1 (Fin.ext h1)
        · exact hb.2 (Fin.ext h0)
        · exact hb.1 (Fin.ext h1)
      · have hne02 : f2 ≠ f0 := fun h => by have := congrArg Fin.val h; dsimp [f0, f2] at this; omega
        refine ⟨fun a ha b hb _ hadj => ?_, by
          simp only [B, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne02, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega⟩
        simp only [B, Finset.mem_erase, Finset.mem_univ, and_true] at ha hb
        rcases hadj with (⟨h0, _⟩ | ⟨_, h2⟩) | (⟨h0, _⟩ | ⟨_, h2⟩)
        · exact ha.2 (Fin.ext h0)
        · exact hb.1 (Fin.ext h2)
        · exact hb.2 (Fin.ext h0)
        · exact ha.1 (Fin.ext h2)
  rw [hset, Finset.card_pair hAB]

-- Lemma 2.6: for n ≥ 5, connected unicyclic G with same poly as U_n is isomorphic to U_n
private lemma lemma_2_6_ge5 {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)} (hG : isUnicyclic G)
    (hsame : ∀ x : ℝ, indPoly G Finset.univ x = indPoly (triLeavesGraph n) Finset.univ x) :
    hasShapeG G (triLeavesGraph n) := by
  have hcnt := indep_count_eq_of_samePoly G Finset.univ (triLeavesGraph n) Finset.univ hsame (n - 2)
  rw [triLeaves_indep_count_n_sub_2 hn] at hcnt
  rcases Finset.card_eq_two.mp hcnt with ⟨A, B, hAB_ne, hAB_eq⟩
  have hA_mem : A ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun S => indSet G S ∧ S.card = n - 2) := by
    rw [hAB_eq]; exact Finset.mem_insert_self A {B}
  have hB_mem : B ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun S => indSet G S ∧ S.card = n - 2) := by
    rw [hAB_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self B)
  have hA_I : indSet G A := (Finset.mem_filter.mp hA_mem).2.1
  have hA_c : A.card = n - 2 := (Finset.mem_filter.mp hA_mem).2.2
  have hB_I : indSet G B := (Finset.mem_filter.mp hB_mem).2.1
  have hB_c : B.card = n - 2 := (Finset.mem_filter.mp hB_mem).2.2
  have hu_le : (A ∪ B).card ≤ n := by
    calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := Fintype.card_fin n
  have hiu := Finset.card_union_add_card_inter A B
  have hinter_lt : (A ∩ B).card < n - 2 := by
    by_contra hge
    push Not at hge
    have hEqA : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hEqB : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hAB_ne (hEqA.symm.trans hEqB)
  have hcases : (A ∪ B).card = n - 1 ∨ (A ∪ B).card = n := by omega
  rcases hcases with hu_n1 | hu_n
  · -- Case 1: |A ∪ B| = n - 1, |A ∩ B| = n - 3
    have hcomp_card : (Finset.univ \ (A ∪ B)).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hu_n1]; omega
    rcases Finset.card_eq_one.mp hcomp_card with ⟨v, hv_eq⟩
    have hv_not : v ∉ A ∪ B := by
      have hm : v ∈ Finset.univ \ (A ∪ B) := by rw [hv_eq]; exact Finset.mem_singleton_self v
      exact (Finset.mem_sdiff.mp hm).2
    have hAB_sdiff : (A \ B).card = 1 := by
      have := Finset.card_sdiff_add_card_inter A B; omega
    have hBA_sdiff : (B \ A).card = 1 := by
      have := Finset.card_sdiff_add_card_inter B A
      rw [Finset.inter_comm] at this; omega
    rcases Finset.card_eq_one.mp hAB_sdiff with ⟨a, ha_eq⟩
    rcases Finset.card_eq_one.mp hBA_sdiff with ⟨b, hb_eq⟩
    have haA : a ∈ A := (Finset.mem_sdiff.mp (by rw [ha_eq]; exact Finset.mem_singleton_self a)).1
    have haNB : a ∉ B := (Finset.mem_sdiff.mp (by rw [ha_eq]; exact Finset.mem_singleton_self a)).2
    have hbB : b ∈ B := (Finset.mem_sdiff.mp (by rw [hb_eq]; exact Finset.mem_singleton_self b)).1
    have hbNA : b ∉ A := (Finset.mem_sdiff.mp (by rw [hb_eq]; exact Finset.mem_singleton_self b)).2
    have hab_ne : a ≠ b := fun h => hbNA (h ▸ haA)
    have hva_ne : v ≠ a := fun h => hv_not (h ▸ Finset.mem_union_left B haA)
    have hvb_ne : v ≠ b := fun h => hv_not (h ▸ Finset.mem_union_right A hbB)
    -- Every directed edge of G must be either incident to v, or (a, b), or (b, a)!
    let E_all : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => G.Adj e.1 e.2)
    let E_max : Finset (Fin n × Fin n) :=
      (Finset.univ : Finset (Fin n × Fin n)).filter (fun e =>
        (e.1 = v ∧ e.2 ≠ v) ∨ (e.2 = v ∧ e.1 ≠ v) ∨ (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a))
    have hE_sub : E_all ⊆ E_max := by
      intro ⟨x, y⟩ hxy
      have hadj : G.Adj x y := (Finset.mem_filter.mp hxy).2
      have hxy_ne : x ≠ y := G.ne_of_adj hadj
      simp only [E_max, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hxv : x = v
      · left; exact ⟨hxv, hxv ▸ hxy_ne.symm⟩
      · by_cases hyv : y = v
        · right; left; exact ⟨hyv, hyv ▸ hxy_ne⟩
        · have hx_u : x ∈ A ∪ B := by
            by_contra hnu
            have hm : x ∈ Finset.univ \ (A ∪ B) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnu⟩
            rw [hv_eq, Finset.mem_singleton] at hm
            exact hxv hm
          have hy_u : y ∈ A ∪ B := by
            by_contra hnu
            have hm : y ∈ Finset.univ \ (A ∪ B) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hnu⟩
            rw [hv_eq, Finset.mem_singleton] at hm
            exact hyv hm
          by_cases hxA : x ∈ A
          · have hyNA : y ∉ A := fun hyA => hA_I x hxA y hyA hxy_ne hadj
            have hyB : y ∈ B := (Finset.mem_union.mp hy_u).resolve_left hyNA
            have hxNB : x ∉ B := fun hxB => hB_I x hxB y hyB hxy_ne hadj
            have hxa : x = a := by
              have : x ∈ A \ B := Finset.mem_sdiff.mpr ⟨hxA, hxNB⟩
              rw [ha_eq, Finset.mem_singleton] at this; exact this
            have hyb : y = b := by
              have : y ∈ B \ A := Finset.mem_sdiff.mpr ⟨hyB, hyNA⟩
              rw [hb_eq, Finset.mem_singleton] at this; exact this
            right; right; left; exact ⟨hxa, hyb⟩
          · have hxB : x ∈ B := (Finset.mem_union.mp hx_u).resolve_left hxA
            have hyNB : y ∉ B := fun hyB => hB_I x hxB y hyB hxy_ne hadj
            have hyA : y ∈ A := (Finset.mem_union.mp hy_u).resolve_right hyNB
            have hxb : x = b := by
              have : x ∈ B \ A := Finset.mem_sdiff.mpr ⟨hxB, hxA⟩
              rw [hb_eq, Finset.mem_singleton] at this; exact this
            have hya : y = a := by
              have : y ∈ A \ B := Finset.mem_sdiff.mpr ⟨hyA, hyNB⟩
              rw [ha_eq, Finset.mem_singleton] at this; exact this
            right; right; right; exact ⟨hxb, hya⟩
    -- Compute E_max.card = 2 * n
    have hE_max_card : E_max.card = 2 * n := by
      let S1 := (Finset.univ.erase v).map ⟨fun w => (v, w), fun _ _ h => by simpa using h⟩
      let S2 := (Finset.univ.erase v).map ⟨fun w => (w, v), fun _ _ h => by simpa using h⟩
      let S3 : Finset (Fin n × Fin n) := {(a, b), (b, a)}
      have hEq : E_max = (S1 ∪ S2) ∪ S3 := by
        ext ⟨x, y⟩
        simp only [E_max, S1, S2, S3, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_map, Finset.mem_erase,
          Prod.mk.injEq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨rfl, hne⟩ | ⟨rfl, hne⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · left; left; exact ⟨y, ⟨hne, trivial⟩, rfl⟩
          · left; right; exact ⟨x, ⟨hne, trivial⟩, rfl⟩
          · right; left; exact ⟨rfl, rfl⟩
          · right; right; exact ⟨rfl, rfl⟩
        · rintro ((⟨w, ⟨hne, _⟩, hw⟩ | ⟨w, ⟨hne, _⟩, hw⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
          · cases hw; left; exact ⟨rfl, hne⟩
          · cases hw; right; left; exact ⟨rfl, hne⟩
          · right; right; left; exact ⟨rfl, rfl⟩
          · right; right; right; exact ⟨rfl, rfl⟩
      have hd12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [S1, S2, Finset.mem_map, Finset.mem_erase] at h1 h2
        rcases h1 with ⟨w1, ⟨hw1, _⟩, h1eq⟩
        rcases h2 with ⟨w2, _, h2eq⟩
        cases h1eq; cases h2eq
        exact hw1 rfl
      have hd123 : Disjoint (S1 ∪ S2) S3 := by
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [S1, S2, S3, Finset.mem_union, Finset.mem_map, Finset.mem_erase,
          Prod.mk.injEq, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with (⟨w, _, hw⟩ | ⟨w, _, hw⟩) <;> rcases h2 with (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
        · cases hw; exact hva_ne h1'
        · cases hw; exact hvb_ne h1'
        · cases hw; exact hvb_ne h2'
        · cases hw; exact hva_ne h2'
      rw [hEq, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
      have hc1 : S1.card = n - 1 := by simp [S1]
      have hc2 : S2.card = n - 1 := by simp [S2]
      have hc3 : S3.card = 2 := Finset.card_pair (fun h => hab_ne (Prod.mk.inj h).1)
      omega
    have hE_eq : E_all = E_max := Finset.eq_of_subset_of_card_le hE_sub (by rw [hE_max_card, hG.2])
    -- Build bijection e : Fin n ≃ Fin n sending v ↦ 0, a ↦ 1, b ↦ 2
    have hG_adj : ∀ x y : Fin n, G.Adj x y ↔
        (x = v ∧ y ≠ v) ∨ (y = v ∧ x ≠ v) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
      intro x y
      have h := Finset.ext_iff.mp hE_eq (x, y)
      simp only [E_all, E_max, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
    exact hasShapeG_triLeaves_of_adj (by omega) G v a b hva_ne hvb_ne hab_ne hG_adj
  · -- Case 2: |A ∪ B| = n, |A \ B| = 2, |B \ A| = 2, so at most 8 directed edges, contradicting 2*n ≥ 10
    exfalso
    have hAB_c : (A \ B).card = 2 := by have := Finset.card_sdiff_add_card_inter A B; omega
    have hBA_c : (B \ A).card = 2 := by
      have := Finset.card_sdiff_add_card_inter B A; rw [Finset.inter_comm] at this; omega
    have hsub : (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => G.Adj e.1 e.2) ⊆
        ((A \ B) ×ˢ (B \ A)) ∪ ((B \ A) ×ˢ (A \ B)) := by
      intro ⟨x, y⟩ hxy
      have hadj : G.Adj x y := (Finset.mem_filter.mp hxy).2
      have hxy_ne : x ≠ y := G.ne_of_adj hadj
      have hu_univ : A ∪ B = Finset.univ :=
        Finset.eq_univ_of_card (A ∪ B) (by rw [hu_n, Fintype.card_fin])
      have hx_u : x ∈ A ∪ B := by rw [hu_univ]; exact Finset.mem_univ x
      have hy_u : y ∈ A ∪ B := by rw [hu_univ]; exact Finset.mem_univ y
      rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
      by_cases hxA : x ∈ A
      · have hyNA : y ∉ A := fun hyA => hA_I x hxA y hyA hxy_ne hadj
        have hyB : y ∈ B := (Finset.mem_union.mp hy_u).resolve_left hyNA
        have hxNB : x ∉ B := fun hxB => hB_I x hxB y hyB hxy_ne hadj
        left; exact ⟨Finset.mem_sdiff.mpr ⟨hxA, hxNB⟩, Finset.mem_sdiff.mpr ⟨hyB, hyNA⟩⟩
      · have hxB : x ∈ B := (Finset.mem_union.mp hx_u).resolve_left hxA
        have hyNB : y ∉ B := fun hyB => hB_I x hxB y hyB hxy_ne hadj
        have hyA : y ∈ A := (Finset.mem_union.mp hy_u).resolve_right hyNB
        right; exact ⟨Finset.mem_sdiff.mpr ⟨hxB, hxA⟩, Finset.mem_sdiff.mpr ⟨hyA, hyNB⟩⟩
    have hle := Finset.card_le_card hsub
    rw [hG.2] at hle
    have hle2 : (((A \ B) ×ˢ (B \ A)) ∪ ((B \ A) ×ˢ (A \ B))).card ≤
        ((A \ B) ×ˢ (B \ A)).card + ((B \ A) ×ˢ (A \ B)).card := Finset.card_union_le _ _
    simp only [Finset.card_product, hAB_c, hBA_c] at hle2
    omega

private noncomputable def dirEdgeCard {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => G.Adj p.1 p.2)).card

-- ============================================================================
-- Section 3B: Leaf-swing reduction, C_n <= G, Theorem 2.5, G <= U_n, and final theorem
-- ============================================================================

-- Every connected graph on Fin n (n >= 1) has at least 2*(n - 1) directed edges.
private lemma dirEdgeCard_ge_of_connected {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (hc : G.Connected) : 2 * (n - 1) ≤ dirEdgeCard G := by
  classical
  -- Prove by induction on m (1 <= m <= n) that there exists S : Finset (Fin n) with S.card = m
  -- and at least 2*(m - 1) directed edges inside S x S.
  have hbuild : ∀ m, 1 ≤ m → m ≤ n →
      ∃ S : Finset (Fin n), S.card = m ∧
        2 * (m - 1) ≤ ((Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2)).card := by
    intro m hm hmn
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨{⟨0, by omega⟩}, by simp, by omega⟩
      · rcases ih (by omega) (by omega) with ⟨S, hSc, hSe⟩
        have hS_lt : S.card < (Finset.univ : Finset (Fin n)).card := by
          rw [hSc, Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨y, _, hyS⟩ := Finset.exists_mem_notMem_of_card_lt_card hS_lt
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        -- Find an edge crossing from S to univ  S using connectedness from x0 to y
        have hcross_walk : ∀ x y, G.Walk x y → x ∈ S → y ∉ S → ∃ a ∈ S, ∃ b, b ∉ S ∧ G.Adj a b := by
          intro x y p
          induction p with
          | nil => intro hx hy; exact absurd hx hy
          | @cons u v w huv p' ihp =>
            intro hu hw
            by_cases hvS : v ∈ S
            · exact ihp hvS hw
            · exact ⟨u, hu, v, hvS, huv⟩
        have hcross : ∃ a ∈ S, ∃ b, b ∉ S ∧ G.Adj a b := by
          obtain ⟨p⟩ := hc x0 y
          exact hcross_walk x0 y p hx0 hyS
        rcases hcross with ⟨a, haS, b, hbS, hab⟩
        refine ⟨insert b S, by rw [Finset.card_insert_of_notMem hbS, hSc], ?_⟩
        set E_old := (Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2)
        set E_new := (Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => p.1 ∈ insert b S ∧ p.2 ∈ insert b S ∧ G.Adj p.1 p.2)
        have hsub : E_old ∪ {(a, b), (b, a)} ⊆ E_new := by
          intro p hp
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, E_old, E_new,
            Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rcases hp with ⟨h1, h2, h3⟩ | rfl | rfl
          · exact ⟨Or.inr h1, Or.inr h2, h3⟩
          · exact ⟨Or.inr haS, Or.inl rfl, hab⟩
          · exact ⟨Or.inl rfl, Or.inr haS, G.adj_symm hab⟩
        have hdisj : Disjoint E_old {(a, b), (b, a)} := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [E_old, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp2
          rcases hp2 with rfl | rfl
          · exact hbS hp1.2.1
          · exact hbS hp1.1
        have hpair : ({(a, b), (b, a)} : Finset (Fin n × Fin n)).card = 2 := by
          rw [Finset.card_pair]
          intro heq
          exact G.ne_of_adj hab (Prod.mk.inj heq).1
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, hpair] at hle
        omega
  rcases hbuild n hn le_rfl with ⟨S, hSc, hSe⟩
  have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by rw [hSc, Fintype.card_fin])
  rw [hS_univ] at hSe
  have heq : ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 ∈ Finset.univ ∧ p.2 ∈ Finset.univ ∧ G.Adj p.1 p.2)) =
      (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => G.Adj p.1 p.2) := by
    ext p; simp
  rw [heq] at hSe
  exact hSe

-- Helper: deleting an edge from a connected graph stays connected if the endpoints remain reachable.
private lemma connected_deleteEdge_of_reachable {V : Type*} [Nonempty V] (G : SimpleGraph V)
    (hc : G.Connected) {a b : V} (hreach : (deleteEdge G a b).Reachable a b) :
    (deleteEdge G a b).Connected := by
  refine SimpleGraph.Connected.mk fun x y => ?_
  obtain ⟨p⟩ := hc x y
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w huv p' ih =>
    have hstep : (deleteEdge G a b).Reachable u v := by
      by_cases h1 : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hreach
        · exact hreach.symm
      · exact SimpleGraph.Adj.reachable ⟨huv, h1⟩
    exact hstep.trans ih

-- Helper: dirEdgeCard of deleteEdge when G.Adj a b.
private lemma dirEdgeCard_deleteEdge {n : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n} (hab : G.Adj a b) :
    dirEdgeCard (deleteEdge G a b) + 2 = dirEdgeCard G := by
  classical
  set E1 := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => (deleteEdge G a b).Adj p.1 p.2)
  set E2 := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => G.Adj p.1 p.2)
  have hunion : E2 = E1 ∪ {(a, b), (b, a)} := by
    ext ⟨x, y⟩
    rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    simp only [E1, E2, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    change G.Adj x y ↔ (G.Adj x y ∧ ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a))) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    constructor
    · intro h
      by_cases hEq : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
      · exact Or.inr hEq
      · exact Or.inl ⟨h, hEq⟩
    · rintro (⟨h, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h
      · exact hab
      · exact G.adj_symm hab
  have hdisj : Disjoint E1 {(a, b), (b, a)} := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    have h1' : (deleteEdge G a b).Adj x y := (Finset.mem_filter.mp h1).2
    simp only [deleteEdge] at h1'
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h2
    exact h1'.2 h2
  have hpair : ({(a, b), (b, a)} : Finset (Fin n × Fin n)).card = 2 := by
    rw [Finset.card_pair]
    intro h; exact G.ne_of_adj hab (Prod.mk.inj h).1
  change E1.card + 2 = E2.card
  rw [hunion, Finset.card_union_of_disjoint hdisj, hpair]

-- Number of leaves (degree-1 vertices) in G.
private noncomputable def leafCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v : Fin n => G.degree v = 1)).card

-- From any leaf u in a connected unicyclic graph, there is a unique induced path p 0 = u, ..., p k
-- where deg(p 1) = ... = deg(p (k-1)) = 2 and deg(p k) >= 3.
private lemma leaf_path_exists {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (hG : isUnicyclic G) (u : Fin n) (hu : G.degree u = 1) :
    ∃ (k : ℕ) (p : ℕ → Fin n), 1 ≤ k ∧ p 0 = u ∧
      (∀ i < k, G.Adj (p i) (p (i + 1))) ∧
      (∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧
      (∀ i, 0 < i → i < k → G.degree (p i) = 2) ∧
      3 ≤ G.degree (p k) := by
  classical
  -- Step function: given (prev, curr) with G.Adj prev curr and deg(curr) = 2, pick the unique other neighbor.
  have hex_other : ∀ prev curr : Fin n, G.Adj prev curr → G.degree curr = 2 →
      ∃ w, G.Adj curr w ∧ w ≠ prev := by
    intro prev curr hadj hdeg
    have hcard : ((G.neighborFinset curr).erase prev).card = 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hadj)),
        SimpleGraph.card_neighborFinset_eq_degree, hdeg]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset curr).erase prev).card)
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
    exact ⟨w, hw.2, hw.1⟩
  -- Unique neighbor of leaf u
  have hu_nb : (G.neighborFinset u).Nonempty := by
    rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree, hu]; omega
  let u1 : Fin n := Classical.choose hu_nb
  have hu1_adj : G.Adj u u1 := (SimpleGraph.mem_neighborFinset G _ _).mp (Classical.choose_spec hu_nb)
  have hu_uniq : ∀ w, G.Adj u w → w = u1 := by
    intro w hw
    have h1 : G.neighborFinset u = {u1} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hu1_adj, fun x hx => ?_⟩
      have hsub : {u1, x} ⊆ G.neighborFinset u := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hu1_adj
        · exact hx
      by_contra hne
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hne), SimpleGraph.card_neighborFinset_eq_degree, hu] at hle
      omega
    exact Finset.mem_singleton.mp (h1 ▸ (SimpleGraph.mem_neighborFinset G _ _).mpr hw)
  -- Build a maximal path p_seq : ℕ → Fin n starting with p_seq 0 = u, p_seq 1 = u1,
  -- continuing while deg = 2, and staying put once deg != 2.
  let nextPair : Fin n × Fin n → Fin n × Fin n := fun ⟨prev, curr⟩ =>
    if h : G.Adj prev curr ∧ G.degree curr = 2 then
      (curr, Classical.choose (hex_other prev curr h.1 h.2))
    else (prev, curr)
  let pairSeq : ℕ → Fin n × Fin n := fun t => nextPair^[t] (u, u1)
  let p : ℕ → Fin n := fun i =>
    match i with
    | 0 => u
    | t + 1 => (pairSeq t).2
  have hp0 : p 0 = u := rfl
  have hp1 : p 1 = u1 := rfl
  -- Check that before stopping, every step is an adjacency, distinct from previous, and deg = 2
  have hstop_exists : ∃ k, 1 ≤ k ∧ G.degree (p k) ≠ 2 := by
    by_contra hall
    push Not at hall
    -- If G.degree (p k) = 2 for all k >= 1, then all p k are distinct by induction, impossible on Fin n!
    have hstep_all : ∀ t, G.Adj (pairSeq t).1 (pairSeq t).2 ∧ (pairSeq t).1 = p t := by
      intro t
      induction t with
      | zero => exact ⟨hu1_adj, rfl⟩
      | succ m ih =>
        have hdeg : G.degree (pairSeq m).2 = 2 := hall (m + 1) (by omega)
        have hps : pairSeq (m + 1) = nextPair (pairSeq m) := Function.iterate_succ_apply' nextPair m _
        rw [hps]; simp only [nextPair, ih.1, hdeg, and_self, ↓reduceDIte]
        exact ⟨(Classical.choose_spec (hex_other _ _ ih.1 hdeg)).1, rfl⟩
    have hp_adj_all : ∀ i, G.Adj (p i) (p (i + 1)) := fun i => by
      have h := hstep_all i
      rw [← h.2]; exact h.1
    have hp_ne2 : ∀ i, p (i + 2) ≠ p i := by
      intro i
      have h1 := hstep_all i
      have hdeg : G.degree (pairSeq i).2 = 2 := hall (i + 1) (by omega)
      have hps : pairSeq (i + 1) = nextPair (pairSeq i) := Function.iterate_succ_apply' nextPair i _
      change (pairSeq (i + 1)).2 ≠ p i
      rw [hps]; simp only [nextPair, h1.1, hdeg, and_self, ↓reduceDIte, ← h1.2]
      exact (Classical.choose_spec (hex_other _ _ h1.1 hdeg)).2
    -- Every p i is distinct (if p i = p j with i < j, take minimal j and contradict deg <= 2)
    have hp_inj : Function.Injective p := by
      by_contra hni
      have hex_dup : ∃ j, ∃ i < j, p i = p j := by
        unfold Function.Injective at hni; push Not at hni
        rcases hni with ⟨a, b, hab, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨b, a, hlt, hab⟩
        · exact ⟨a, b, hgt, hab.symm⟩
      set j := Nat.find hex_dup
      have hjspec : ∃ i < j, p i = p j := Nat.find_spec hex_dup
      rcases hjspec with ⟨i, hij, hpeq⟩
      have hmin : ∀ j' < j, ∀ i' < j', p i' ≠ p j' := fun j' hj' i' hi' h =>
        Nat.find_min hex_dup hj' ⟨i', hi', h⟩
      by_cases hi0 : i = 0
      · subst hi0
        have hj1 : j ≠ 1 := fun h => G.ne_of_adj (hp_adj_all 0) (by rw [hpeq, h])
        have hjge2 : 2 ≤ j := by omega
        have hadj0 : G.Adj u (p (j - 1)) := by
          have hjeq : (j - 1) + 1 = j := by omega
          rw [← hp0, hpeq, ← hjeq]
          exact G.adj_symm (hp_adj_all (j - 1))
        have h1eq : p (j - 1) = p 1 := hu_uniq _ hadj0
        by_cases hj2 : j = 2
        · rw [hj2] at hpeq; exact hp_ne2 0 hpeq.symm
        · exact hmin (j - 1) (by omega) 1 (by omega) h1eq.symm
      · -- i >= 1: p i has degree 2, neighbors p (i-1) and p (i+1), and also p (j-1)!
        have hj_gt : i + 1 < j := by
          by_contra hle
          have hjeq : j = i + 1 := by omega
          rw [hjeq] at hpeq
          exact G.ne_of_adj (hp_adj_all i) hpeq
        have hadj_jm1 : G.Adj (p i) (p (j - 1)) := by
          have hjeq : (j - 1) + 1 = j := by omega
          rw [hpeq, ← hjeq]
          exact G.adj_symm (hp_adj_all (j - 1))
        have hdeg_i : G.degree (p i) = 2 := hall i (by omega)
        have hnb1 : p (i - 1) ∈ G.neighborFinset (p i) := by
          rw [SimpleGraph.mem_neighborFinset, show i = (i - 1) + 1 by omega]
          exact G.adj_symm (hp_adj_all (i - 1))
        have hnb2 : p (i + 1) ∈ G.neighborFinset (p i) :=
          (SimpleGraph.mem_neighborFinset G _ _).mpr (hp_adj_all i)
        have hnb3 : p (j - 1) ∈ G.neighborFinset (p i) :=
          (SimpleGraph.mem_neighborFinset G _ _).mpr hadj_jm1
        have hne12 : p (i - 1) ≠ p (i + 1) := by
          have := hp_ne2 (i - 1)
          rw [show i - 1 + 2 = i + 1 by omega] at this
          exact this.symm
        have hsub : {p (i - 1), p (i + 1)} ⊆ G.neighborFinset (p i) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have heq_nb : G.neighborFinset (p i) = {p (i - 1), p (i + 1)} :=
          (Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_pair hne12, SimpleGraph.card_neighborFinset_eq_degree, hdeg_i])).symm
        rw [heq_nb, Finset.mem_insert, Finset.mem_singleton] at hnb3
        rcases hnb3 with hEq | hEq
        · exact hmin (j - 1) (by omega) (i - 1) (by omega) hEq.symm
        · by_cases hjm : i + 1 = j - 1
          · have hjeq : j = i + 2 := by omega
            rw [hjeq] at hpeq; exact hp_ne2 i hpeq.symm
          · exact hmin (j - 1) (by omega) (i + 1) (by omega) hEq.symm
    have hle := Fintype.card_le_of_injective (fun t : Fin (n + 1) => p t.val) (fun a b h => Fin.ext (hp_inj h)); simp at hle
  -- Let k be the smallest index >= 1 with deg(p k) != 2
  let k := Nat.find hstop_exists
  have hk_spec : 1 ≤ k ∧ G.degree (p k) ≠ 2 := Nat.find_spec hstop_exists
  have hk_deg2 : ∀ i, 0 < i → i < k → G.degree (p i) = 2 := by
    intro i hi hik
    by_contra hne
    exact Nat.find_min hstop_exists hik ⟨hi, hne⟩
  have hstep_lt : ∀ t, t < k → G.Adj (pairSeq t).1 (pairSeq t).2 ∧ (pairSeq t).1 = p t := by
    intro t ht
    induction t with
    | zero => exact ⟨hu1_adj, rfl⟩
    | succ m ih =>
      have ihm := ih (by omega)
      have hdeg : G.degree (pairSeq m).2 = 2 := hk_deg2 (m + 1) (by omega) ht
      have hps : pairSeq (m + 1) = nextPair (pairSeq m) := Function.iterate_succ_apply' nextPair m _
      rw [hps]; simp only [nextPair, ihm.1, hdeg, and_self, ↓reduceDIte]
      exact ⟨(Classical.choose_spec (hex_other _ _ ihm.1 hdeg)).1, rfl⟩
  have hp_adj : ∀ i < k, G.Adj (p i) (p (i + 1)) := fun i hi => by
    have h := hstep_lt i hi
    rw [← h.2]; exact h.1
  have hp_ne2 : ∀ i, i + 1 < k → p (i + 2) ≠ p i := by
    intro i hi
    have h1 := hstep_lt i (by omega)
    have hdeg : G.degree (pairSeq i).2 = 2 := hk_deg2 (i + 1) (by omega) hi
    have hps : pairSeq (i + 1) = nextPair (pairSeq i) := Function.iterate_succ_apply' nextPair i _
    change (pairSeq (i + 1)).2 ≠ p i
    rw [hps]; simp only [nextPair, h1.1, hdeg, and_self, ↓reduceDIte, ← h1.2]
    exact (Classical.choose_spec (hex_other _ _ h1.1 hdeg)).2
  -- Distinctness on 0..k
  have hp_inj : ∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j := by
    by_contra hni
    push Not at hni
    have hex_dup : ∃ j, j ≤ k ∧ ∃ i < j, p i = p j := by
      rcases hni with ⟨a, ha, b, hb, hab, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨b, hb, a, hlt, hab⟩
      · exact ⟨a, ha, b, hgt, hab.symm⟩
    set j := Nat.find hex_dup
    have hjspec : j ≤ k ∧ ∃ i < j, p i = p j := Nat.find_spec hex_dup
    rcases hjspec with ⟨hjk, i, hij, hpeq⟩
    have hmin : ∀ j' < j, ∀ i' < j', p i' ≠ p j' := fun j' hj' i' hi' h =>
      Nat.find_min hex_dup hj' ⟨by omega, i', hi', h⟩
    by_cases hi0 : i = 0
    · subst hi0
      have hj1 : j ≠ 1 := fun h => G.ne_of_adj (hp_adj 0 (by omega)) (by rw [hpeq, h])
      have hadj0 : G.Adj u (p (j - 1)) := by
        have hjeq : (j - 1) + 1 = j := by omega
        rw [← hp0, hpeq, ← hjeq]
        exact G.adj_symm (hp_adj (j - 1) (by omega))
      have h1eq : p (j - 1) = p 1 := hu_uniq _ hadj0
      by_cases hj2 : j = 2
      · rw [hj2] at hpeq; exact hp_ne2 0 (by omega) hpeq.symm
      · exact hmin (j - 1) (by omega) 1 (by omega) h1eq.symm
    · have hj_gt : i + 1 < j := by
        by_contra hle
        have hjeq : j = i + 1 := by omega
        rw [hjeq] at hpeq
        exact G.ne_of_adj (hp_adj i (by omega)) hpeq
      have hadj_jm1 : G.Adj (p i) (p (j - 1)) := by
        have hjeq : (j - 1) + 1 = j := by omega
        rw [hpeq, ← hjeq]
        exact G.adj_symm (hp_adj (j - 1) (by omega))
      have hdeg_i : G.degree (p i) = 2 := hk_deg2 i (by omega) (by omega)
      have hnb1 : p (i - 1) ∈ G.neighborFinset (p i) := by
        rw [SimpleGraph.mem_neighborFinset, show i = (i - 1) + 1 by omega]
        exact G.adj_symm (hp_adj (i - 1) (by omega))
      have hnb2 : p (i + 1) ∈ G.neighborFinset (p i) :=
        (SimpleGraph.mem_neighborFinset G _ _).mpr (hp_adj i (by omega))
      have hnb3 : p (j - 1) ∈ G.neighborFinset (p i) :=
        (SimpleGraph.mem_neighborFinset G _ _).mpr hadj_jm1
      have hne12 : p (i - 1) ≠ p (i + 1) := by
        have := hp_ne2 (i - 1) (by omega)
        rw [show i - 1 + 2 = i + 1 by omega] at this
        exact this.symm
      have hsub : {p (i - 1), p (i + 1)} ⊆ G.neighborFinset (p i) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have heq_nb : G.neighborFinset (p i) = {p (i - 1), p (i + 1)} :=
        (Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_pair hne12, SimpleGraph.card_neighborFinset_eq_degree, hdeg_i])).symm
      rw [heq_nb, Finset.mem_insert, Finset.mem_singleton] at hnb3
      rcases hnb3 with hEq | hEq
      · exact hmin (j - 1) (by omega) (i - 1) (by omega) hEq.symm
      · by_cases hjm : i + 1 = j - 1
        · have hjeq : j = i + 2 := by omega
          rw [hjeq] at hpeq; exact hp_ne2 i (by omega) hpeq.symm
        · exact hmin (j - 1) (by omega) (i + 1) (by omega) hEq.symm
  -- Finally, G.degree (p k) >= 3 (cannot be 0 by connectedness, cannot be 1 because then {p 0..p k} is closed!)
  have hdeg_pos : 1 ≤ G.degree (p k) := degree_pos_of_connected (by omega) hG.1 (p k)
  have hdeg_ne1 : G.degree (p k) ≠ 1 := by
    intro hdeg1
    -- Then S = {p 0, ..., p k} is closed under G.Adj, so S = univ, contradicting exists_deg_ge_three_of_leaf!
    set S : Finset (Fin n) := (Finset.range (k + 1)).image p
    have hS_closed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S := by
      intro x hx y hxy
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      by_cases hi0 : i = 0
      · subst hi0
        have hy1 : y = p 1 := hu_uniq y hxy
        rw [hy1]; exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
      · by_cases hik : i = k
        · subst hik
          -- deg(p k) = 1 and p (k - 1) is adjacent to p k, so y = p (k - 1)
          have hkm1 : G.Adj (p k) (p (k - 1)) := by
            rw [show k = (k - 1) + 1 by omega]; exact G.adj_symm (hp_adj (k - 1) (by omega))
          have hsub : {p (k - 1), y} ⊆ G.neighborFinset (p k) := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset G _ _).mpr ‹_›
          have hy_eq : y = p (k - 1) := by
            by_contra hne
            have hle := Finset.card_le_card hsub
            rw [Finset.card_pair (Ne.symm hne), SimpleGraph.card_neighborFinset_eq_degree, hdeg1] at hle
            omega
          rw [hy_eq]; exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
        · have hdeg_i : G.degree (p i) = 2 := hk_deg2 i (by omega) (by omega)
          have hnb1 : p (i - 1) ∈ G.neighborFinset (p i) := by
            rw [SimpleGraph.mem_neighborFinset, show i = (i - 1) + 1 by omega]
            exact G.adj_symm (hp_adj (i - 1) (by omega))
          have hnb2 : p (i + 1) ∈ G.neighborFinset (p i) :=
            (SimpleGraph.mem_neighborFinset G _ _).mpr (hp_adj i (by omega))
          have hne12 : p (i - 1) ≠ p (i + 1) := by
            have := hp_ne2 (i - 1) (by omega)
            rw [show i - 1 + 2 = i + 1 by omega] at this
            exact this.symm
          have hsub : {p (i - 1), p (i + 1)} ⊆ G.neighborFinset (p i) := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have heq_nb : G.neighborFinset (p i) = {p (i - 1), p (i + 1)} :=
            (Finset.eq_of_subset_of_card_le hsub (by
              rw [Finset.card_pair hne12, SimpleGraph.card_neighborFinset_eq_degree, hdeg_i])).symm
          have hy_mem : y ∈ ({p (i - 1), p (i + 1)} : Finset (Fin n)) :=
            heq_nb ▸ (SimpleGraph.mem_neighborFinset G _ _).mpr hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
          rcases hy_mem with rfl | rfl
          · exact Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), rfl⟩
          · exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), rfl⟩
    have hwalk_S : ∀ x y, G.Walk x y → x ∈ S → y ∈ S := by
      intro x y w
      induction w with
      | nil => exact id
      | @cons a b c hab _ ih => intro ha; exact ih (hS_closed a ha b hab)
    have hS_univ : ∀ v : Fin n, v ∈ S := by
      intro v
      obtain ⟨w⟩ := hG.1 u v
      exact hwalk_S u v w (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), hp0⟩)
    obtain ⟨v3, hv3⟩ := exists_deg_ge_three_of_leaf hG hu
    rcases Finset.mem_image.mp (hS_univ v3) with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0; rw [hp0, hu] at hv3; omega
    · by_cases hik : i = k
      · subst hik; omega
      · have := hk_deg2 i (by omega) (by omega); omega
  exact ⟨k, p, hk_spec.1, hp0, hp_adj, hp_inj, hk_deg2, by omega⟩

-- Leaf-swing graph: delete edge {v, w} and add edge {u, w}.
private def swingGraph {V : Type*} (G : SimpleGraph V) (v w u : V) (huw : u ≠ w) : SimpleGraph V where
  Adj x y := (G.Adj x y ∧ ¬((x = v ∧ y = w) ∨ (x = w ∧ y = v))) ∨
             (x = u ∧ y = w) ∨ (x = w ∧ y = u)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨G.adj_symm h1, fun h => h2 (by tauto)⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨h1, _⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact G.loopless.irrefl a h1
    · exact huw h2
    · exact huw h2.symm⟩

-- Core leaf-swing step: given connected unicyclic G with a leaf u, produces a connected unicyclic G'
-- with leafCount G' + 1 = leafCount G, indLe G' G, and either:
--   (a) indLt G' G, OR
--   (b) G' is triangle-free AND G is obtained from G' by swinging w from u back to v where v-w-z is a triangle
--       and deg_G(v) = 3, with v, w, z, u, p, k recorded explicitly.
private lemma swing_step {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (hG : isUnicyclic G)
    (u : Fin n) (hu : G.degree u = 1) :
    ∃ (G' : SimpleGraph (Fin n)) (k : ℕ) (p : ℕ → Fin n) (w : Fin n),
      isUnicyclic G' ∧
      leafCount G' + 1 = leafCount G ∧
      1 ≤ k ∧ p 0 = u ∧ G.Adj (p k) w ∧
      (∀ i < k, G.Adj (p i) (p (i + 1))) ∧
      (∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧
      (∀ i, 0 < i → i < k → G.degree (p i) = 2) ∧
      (∃ huw : u ≠ w, G' = swingGraph G (p k) w u huw) ∧
      indLe (indPoly G' Finset.univ) (indPoly G Finset.univ) ∧
      (indLt (indPoly G' Finset.univ) (indPoly G Finset.univ) ∨
        ((∀ a b c : Fin n, G'.Adj a b → G'.Adj b c → ¬ G'.Adj a c) ∧
         G.degree (p k) = 3 ∧
         ∃ z : Fin n, G.Adj (p k) z ∧ G.Adj z w ∧ z ≠ p (k - 1) ∧ z ≠ w)) := by
  classical
  rcases leaf_path_exists hn G hG u hu with ⟨k, p, hk1, hp0, hp_adj, hp_inj, hp_deg2, hpk_deg⟩
  set v := p k
  -- Unique neighbor of u is p 1
  have hu_nb : ∀ x, G.Adj u x → x = p 1 := by
    intro x hx
    have h1 : G.Adj u (p 1) := by rw [← hp0]; exact hp_adj 0 (by omega)
    by_contra hne
    have hsub : {p 1, x} ⊆ G.neighborFinset u := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset G _ _).mpr ‹_›
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hne), SimpleGraph.card_neighborFinset_eq_degree, hu] at hle
    omega
  -- For 0 < i < k, neighbors of p i are exactly p (i - 1) and p (i + 1)
  have hpi_nb : ∀ i, 0 < i → i < k → ∀ x, G.Adj (p i) x → x = p (i - 1) ∨ x = p (i + 1) := by
    intro i hi hik x hx
    have h1 : G.Adj (p i) (p (i - 1)) := by
      have heq : (i - 1) + 1 = i := by omega
      rw [← heq]; exact G.adj_symm (hp_adj (i - 1) (by omega))
    have h2 : G.Adj (p i) (p (i + 1)) := hp_adj i hik
    have hne : p (i - 1) ≠ p (i + 1) := fun h => by
      have := hp_inj (i - 1) (by omega) (i + 1) (by omega) h; omega
    have hsub : {p (i - 1), p (i + 1)} ⊆ G.neighborFinset (p i) := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset G _ _).mpr ‹_›
    have heq : G.neighborFinset (p i) = {p (i - 1), p (i + 1)} :=
      (Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree, hp_deg2 i hi hik])).symm
    have hmem : x ∈ ({p (i - 1), p (i + 1)} : Finset (Fin n)) :=
      heq ▸ (SimpleGraph.mem_neighborFinset G _ _).mpr hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem
  -- Pick a neighbor w of v other than p (k - 1)
  have hkm1_adj : G.Adj v (p (k - 1)) := by
    have heq : (k - 1) + 1 = k := by omega
    change G.Adj (p k) (p (k - 1))
    rw [← heq]; exact G.adj_symm (hp_adj (k - 1) (by omega))
  have hv_rem_card : 2 ≤ ((G.neighborFinset v).erase (p (k - 1))).card := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hkm1_adj),
      SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset v).erase (p (k - 1))).card)
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw_mem
  rcases hw_mem with ⟨hw_ne_km1, hvw⟩
  -- Helper: any neighbor x of v with x != p (k - 1) is NOT in {p 0, ..., p k}
  have hnb_v_not_path : ∀ x, G.Adj v x → x ≠ p (k - 1) → ∀ i ≤ k, x ≠ p i := by
    intro x hvx hxkm1 i hik heq
    subst heq
    by_cases hik' : i = k
    · subst hik'; exact G.loopless.irrefl v hvx
    · by_cases hikm1 : i = k - 1
      · subst hikm1; exact hxkm1 rfl
      · by_cases hi0 : i = 0
        · subst hi0
          have hv1 : v = p 1 := hu_nb v (by rw [← hp0]; exact G.adj_symm hvx)
          have : k = 1 := hp_inj k le_rfl 1 (by omega) hv1
          omega
        · rcases hpi_nb i (by omega) (by omega) v (G.adj_symm hvx) with h1 | h2
          · have := hp_inj k le_rfl (i - 1) (by omega) h1; omega
          · have := hp_inj k le_rfl (i + 1) (by omega) h2; omega
  have hw_not_path : ∀ i ≤ k, w ≠ p i := hnb_v_not_path w hvw hw_ne_km1
  have huw_ne : u ≠ w := by rw [← hp0]; exact (hw_not_path 0 (by omega)).symm
  have huw_not_adj : ¬ G.Adj u w := fun h => hw_not_path 1 (by omega) (hu_nb w h)
  let G' : SimpleGraph (Fin n) := swingGraph G v w u huw_ne
  -- deleteEdge G v w = deleteEdge G' u w
  have hdel_eq : deleteEdge G v w = deleteEdge G' u w := by
    ext x y
    simp only [deleteEdge, G', swingGraph]
    constructor
    · rintro ⟨hxy, hne_vw⟩
      refine ⟨Or.inl ⟨hxy, hne_vw⟩, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact huw_not_adj hxy
      · exact huw_not_adj (G.adj_symm hxy)
    · rintro ⟨(⟨hxy, hne_vw⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hne_uw⟩
      · exact ⟨hxy, hne_vw⟩
      · exact absurd (Or.inl ⟨rfl, rfl⟩) hne_uw
      · exact absurd (Or.inr ⟨rfl, rfl⟩) hne_uw
  have huw' : G'.Adj u w := Or.inr (Or.inl ⟨rfl, rfl⟩)
  -- G' is connected: every edge of G except {v,w} is in G', and v reaches w via p k - ... - p 0 = u - w
  have hG'_conn : G'.Connected := by
    have hpath_reach : ∀ i ≤ k, G'.Reachable (p i) u := by
      intro i
      induction i with
      | zero => intro _; rw [hp0]
      | succ m ih =>
        intro hm
        have hadj_G : G.Adj (p (m + 1)) (p m) := G.adj_symm (hp_adj m (by omega))
        have hadj_G' : G'.Adj (p (m + 1)) (p m) := by
          left; refine ⟨hadj_G, ?_⟩
          rintro (⟨_, h2⟩ | ⟨h1, _⟩)
          · exact hw_not_path m (by omega) h2.symm
          · exact hw_not_path (m + 1) hm h1.symm
        exact (SimpleGraph.Adj.reachable hadj_G').trans (ih (by omega))
    have hvw_reach : G'.Reachable v w :=
      (hpath_reach k le_rfl).trans (SimpleGraph.Adj.reachable huw')
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine SimpleGraph.Connected.mk fun x y => ?_
    obtain ⟨walk⟩ := hG.1 x y
    induction walk with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      have hstep : G'.Reachable a b := by
        by_cases hEq : (a = v ∧ b = w) ∨ (a = w ∧ b = v)
        · rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hvw_reach
          · exact hvw_reach.symm
        · exact SimpleGraph.Adj.reachable (Or.inl ⟨hab, hEq⟩)
      exact hstep.trans ih
  -- dirEdgeCard G' = dirEdgeCard G = 2 * n
  have hG'_edges : dirEdgeCard G' = 2 * n := by
    have h1 := dirEdgeCard_deleteEdge G hvw
    have h2 := dirEdgeCard_deleteEdge G' huw'
    rw [hdel_eq] at h1
    have hG2 : dirEdgeCard G = 2 * n := hG.2
    omega
  have hG'_uni : isUnicyclic G' := ⟨hG'_conn, hG'_edges⟩
  -- Degree comparisons for leafCount
  have huv_ne : u ≠ v := by rw [← hp0]; exact fun h => by have := hp_inj 0 (by omega) k le_rfl h; omega
  have hvw_ne : v ≠ w := G.ne_of_adj hvw
  have hdeg_u' : G'.degree u = 2 := by
    have hnb : G'.neighborFinset u = insert w (G.neighborFinset u) := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert]
      simp only [G', swingGraph]
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩)
        · exact Or.inr h1
        · exact Or.inl rfl
        · exact absurd h1 huw_ne
      · rintro (rfl | h1)
        · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
        · left; refine ⟨h1, ?_⟩
          rintro (⟨h2, _⟩ | ⟨h2, _⟩)
          · exact huv_ne h2
          · exact huw_ne h2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
      Finset.card_insert_of_notMem (by rw [SimpleGraph.mem_neighborFinset]; exact huw_not_adj),
      SimpleGraph.card_neighborFinset_eq_degree, hu]
  have hdeg_v' : G'.degree v + 1 = G.degree v := by
    have hnb : G'.neighborFinset v = (G.neighborFinset v).erase w := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      simp only [G', swingGraph]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact ⟨fun h => h2 (Or.inl ⟨trivial, h⟩), h1⟩
        · exact absurd h1.symm huv_ne
        · exact absurd h1 hvw_ne
      · rintro ⟨hne, h1⟩
        left; refine ⟨h1, ?_⟩
        rintro (⟨_, h2⟩ | ⟨h2, _⟩)
        · exact hne h2
        · exact hvw_ne h2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
      Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hvw),
      SimpleGraph.card_neighborFinset_eq_degree]
    omega
  have hdeg_w' : G'.degree w = G.degree w := by
    have hnb : G'.neighborFinset w = insert u ((G.neighborFinset w).erase v) := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
      simp only [G', swingGraph]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩)
        · exact Or.inr ⟨fun h => h2 (Or.inr ⟨trivial, h⟩), h1⟩
        · exact absurd h1.symm huw_ne
        · exact Or.inl rfl
      · rintro (rfl | ⟨hne, h1⟩)
        · exact Or.inr (Or.inr ⟨trivial, rfl⟩)
        · left; refine ⟨h1, ?_⟩
          rintro (⟨h2, _⟩ | ⟨_, h2⟩)
          · exact hvw_ne.symm h2
          · exact hne h2
    have hu_nmem : u ∉ (G.neighborFinset w).erase v := by
      simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      intro h; exact huw_not_adj (G.adj_symm h.2)
    have hv_mem : v ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hvw)
    have hdeg_w_pos : 1 ≤ G.degree w := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, hv_mem⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem hu_nmem,
      Finset.card_erase_of_mem hv_mem, SimpleGraph.card_neighborFinset_eq_degree]
    omega
  have hdeg_other' : ∀ x, x ≠ u → x ≠ v → x ≠ w → G'.degree x = G.degree x := by
    intro x hxu hxv hxw
    have hnb : G'.neighborFinset x = G.neighborFinset x := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset]
      simp only [G', swingGraph]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact h1
        · exact absurd h1 hxu
        · exact absurd h1 hxw
      · intro h1
        left; refine ⟨h1, ?_⟩
        rintro (⟨h2, _⟩ | ⟨h2, _⟩)
        · exact hxv h2
        · exact hxw h2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, SimpleGraph.card_neighborFinset_eq_degree]
  have hleaf_eq : leafCount G' + 1 = leafCount G := by
    unfold leafCount
    have hset : Finset.univ.filter (fun x : Fin n => G'.degree x = 1) =
        (Finset.univ.filter (fun x : Fin n => G.degree x = 1)).erase u := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hxu : x = u
      · subst hxu; simp [hdeg_u']
      · by_cases hxv : x = v
        · subst hxv; omega
        · by_cases hxw : x = w
          · subst hxw; simp [hdeg_w', hxu]
          · simp [hdeg_other' x hxu hxv hxw, hxu]
    rw [hset, Finset.card_erase_of_mem (by simp [hu])]
    have : 1 ≤ (Finset.univ.filter (fun x : Fin n => G.degree x = 1)).card :=
      Finset.card_pos.mpr ⟨u, by simp [hu]⟩
    omega
  -- Now construct the embedding phi : U_G -> U_{G'}
  set U_G := (Finset.univ : Finset (Fin n)) \ (closedNbhd G Finset.univ v ∪ closedNbhd G Finset.univ w)
  set U_G' := (Finset.univ : Finset (Fin n)) \ (closedNbhd G' Finset.univ u ∪ closedNbhd G' Finset.univ w)
  have hmem_UG : ∀ x, x ∈ U_G ↔ x ≠ v ∧ ¬ G.Adj v x ∧ x ≠ w ∧ ¬ G.Adj w x := by
    intro x
    simp only [U_G, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      closedNbhd, Finset.mem_filter, not_or]
    tauto
  have hmem_UG' : ∀ x, x ∈ U_G' ↔ x ≠ u ∧ ¬ G'.Adj u x ∧ x ≠ w ∧ ¬ G'.Adj w x := by
    intro x
    simp only [U_G', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      closedNbhd, Finset.mem_filter, not_or]
    tauto
  let phi : Fin n → Fin n := fun x =>
    if h : ∃ i, i + 2 ≤ k ∧ p i = x then p (Classical.choose h + 2) else x
  have hphi_path : ∀ i, i + 2 ≤ k → phi (p i) = p (i + 2) := by
    intro i hi
    have hex : ∃ j, j + 2 ≤ k ∧ p j = p i := ⟨i, hi, rfl⟩
    simp only [phi, hex, ↓reduceDIte]
    have hsp := Classical.choose_spec hex
    have heq : Classical.choose hex = i := hp_inj _ (by omega) i (by omega) hsp.2
    rw [heq]
  have hphi_out : ∀ x, (∀ i ≤ k, x ≠ p i) → phi x = x := by
    intro x hx
    have hnex : ¬ ∃ i, i + 2 ≤ k ∧ p i = x := by
      rintro ⟨i, hi, heq⟩; exact hx i (by omega) heq.symm
    simp only [phi, hnex, ↓reduceDIte]
  -- Every x in U_G is either p i (i + 2 <= k) or outside {p 0..p k}
  have hUG_dichot : ∀ x ∈ U_G, (∃ i, i + 2 ≤ k ∧ p i = x) ∨ (∀ i ≤ k, x ≠ p i) := by
    intro x hx
    rw [hmem_UG] at hx
    by_cases hex : ∃ i ≤ k, p i = x
    · rcases hex with ⟨i, hik, rfl⟩
      left
      have hne_k : i ≠ k := fun h => hx.1 (by rw [h])
      have hne_km1 : i ≠ k - 1 := fun h => hx.2.1 (by rw [h]; exact hkm1_adj)
      exact ⟨i, by omega, rfl⟩
    · right
      intro i hik heq; exact hex ⟨i, hik, heq.symm⟩
  -- phi maps U_G into U_G'
  have hphi_mem : ∀ x ∈ U_G, phi x ∈ U_G' := by
    intro x hx
    rw [hmem_UG']
    rcases hUG_dichot x hx with ⟨i, hi, rfl⟩ | hout
    · rw [hphi_path i hi]
      refine ⟨?_, ?_, hw_not_path (i + 2) (by omega) |>.symm, ?_⟩
      · intro h; rw [← hp0] at h; have := hp_inj (i + 2) (by omega) 0 (by omega) h; omega
      · intro hadj
        rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · have := hu_nb _ h1; have := hp_inj (i + 2) (by omega) 1 (by omega) this; omega
        · exact hw_not_path (i + 2) (by omega) h2.symm
        · exact huw_ne h1
      · intro hadj
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · by_cases hi2k : i + 2 = k
          · rw [hi2k] at h1 h2; exact h2 (Or.inr ⟨rfl, rfl⟩)
          · rcases hpi_nb (i + 2) (by omega) (by omega) w (G.adj_symm h1) with h3 | h3
            · exact hw_not_path (i + 1) (by omega) h3
            · exact hw_not_path (i + 3) (by omega) h3
        · exact huw_ne.symm h1
        · rw [← hp0] at h2; have := hp_inj (i + 2) (by omega) 0 (by omega) h2; omega
    · rw [hphi_out x hout]
      rw [hmem_UG] at hx
      refine ⟨hout 0 (by omega) ∘ (by rw [hp0]; exact id), ?_, hx.2.2.1, ?_⟩
      · intro hadj
        rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hout 1 (by omega) (hu_nb x h1)
        · exact hx.2.2.1 h2
        · exact huw_ne h1
      · intro hadj
        rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hx.2.2.2 h1
        · exact huw_ne.symm h1
        · exact hout 0 (by omega) (by rw [hp0]; exact h2)
  -- phi is injective on U_G
  have hphi_inj : Set.InjOn phi U_G := by
    intro x hx y hy hxy
    rcases hUG_dichot x hx with ⟨i, hi, rfl⟩ | hxout <;>
    rcases hUG_dichot y hy with ⟨j, hj, rfl⟩ | hyout
    · rw [hphi_path i hi, hphi_path j hj] at hxy
      have := hp_inj (i + 2) (by omega) (j + 2) (by omega) hxy
      have : i = j := by omega
      rw [this]
    · rw [hphi_path i hi, hphi_out y hyout] at hxy
      exact absurd hxy.symm (hyout (i + 2) (by omega))
    · rw [hphi_out x hxout, hphi_path j hj] at hxy
      exact absurd hxy (hxout (j + 2) (by omega))
    · rw [hphi_out x hxout, hphi_out y hyout] at hxy
      exact hxy
  -- phi preserves adjacency on U_G
  have hphi_adj : ∀ x ∈ U_G, ∀ y ∈ U_G, G.Adj x y → G'.Adj (phi x) (phi y) := by
    intro x hx y hy hxy
    rcases hUG_dichot x hx with ⟨i, hi, rfl⟩ | hxout <;>
    rcases hUG_dichot y hy with ⟨j, hj, rfl⟩ | hyout
    · rw [hphi_path i hi, hphi_path j hj]
      have hadj_ij : j = i + 1 ∨ i = j + 1 := by
        by_cases hi0 : i = 0
        · subst hi0
          have : p j = p 1 := hu_nb (p j) (by rw [← hp0]; exact hxy)
          have := hp_inj j (by omega) 1 (by omega) this; left; omega
        · rcases hpi_nb i (by omega) (by omega) (p j) hxy with h1 | h1
          · have := hp_inj j (by omega) (i - 1) (by omega) h1; right; omega
          · have := hp_inj j (by omega) (i + 1) (by omega) h1; left; omega
      have hG_next : G.Adj (p (i + 2)) (p (j + 2)) := by
        rcases hadj_ij with rfl | rfl
        · exact hp_adj (i + 2) (by omega)
        · exact G.adj_symm (hp_adj (j + 2) (by omega))
      left; refine ⟨hG_next, ?_⟩
      rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact hw_not_path (j + 2) (by omega) h2.symm
      · exact hw_not_path (i + 2) (by omega) h1.symm
    · exfalso
      by_cases hi0 : i = 0
      · subst hi0; exact hyout 1 (by omega) (hu_nb y (by rw [← hp0]; exact hxy))
      · rcases hpi_nb i (by omega) (by omega) y hxy with h1 | h1
        · exact hyout (i - 1) (by omega) h1
        · exact hyout (i + 1) (by omega) h1
    · exfalso
      by_cases hj0 : j = 0
      · subst hj0; exact hxout 1 (by omega) (hu_nb x (by rw [← hp0]; exact G.adj_symm hxy))
      · rcases hpi_nb j (by omega) (by omega) x (G.adj_symm hxy) with h1 | h1
        · exact hxout (j - 1) (by omega) h1
        · exact hxout (j + 1) (by omega) h1
    · rw [hphi_out x hxout, hphi_out y hyout]
      rw [hmem_UG] at hx hy
      left; refine ⟨hxy, ?_⟩
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hx.1 h1
      · exact hx.2.2.1 h1
  -- Establish indLe (indPoly G' Finset.univ) (indPoly G Finset.univ) and strictness bridge
  have hswap : indLe (indPoly G' Finset.univ) (indPoly G Finset.univ) ∧
      (indLt (indPoly G U_G) (indPoly G' U_G') →
        indLt (indPoly G' Finset.univ) (indPoly G Finset.univ)) := by
    by_cases hne : U_G'.Nonempty
    · have hsub_le : indLe (indPoly G U_G) (indPoly G' U_G') :=
        (indLe_of_embedding G U_G G' U_G' hne phi hphi_mem hphi_inj hphi_adj).1
      exact indLe_of_edge_swap G G' Finset.univ (Finset.mem_univ u) (Finset.mem_univ v)
        (Finset.mem_univ w) hvw huw' hdel_eq hsub_le
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hUG_e : U_G = ∅ := by
        by_contra hne2
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne2
        have := hphi_mem x hx; rw [hne] at this; exact Finset.notMem_empty _ this
      have heq_poly : indPoly G' Finset.univ = indPoly G Finset.univ := by
        funext x
        have h1 := indPoly_delete_edge G Finset.univ (Finset.mem_univ v) (Finset.mem_univ w) hvw x
        have h2 := indPoly_delete_edge G' Finset.univ (Finset.mem_univ u) (Finset.mem_univ w) huw' x
        rw [hdel_eq] at h1
        change indPoly (deleteEdge G' u w) Finset.univ x = indPoly G Finset.univ x + x ^ 2 * indPoly G U_G x at h1
        change indPoly (deleteEdge G' u w) Finset.univ x = indPoly G' Finset.univ x + x ^ 2 * indPoly G' U_G' x at h2
        rw [hUG_e, indPoly_empty] at h1
        rw [hne, indPoly_empty] at h2
        linarith
      refine ⟨?_, ?_⟩
      · rw [heq_poly]; exact indLe_refl_graph G Finset.univ ⟨u, Finset.mem_univ u⟩
      · rintro ⟨r, hr, _, _⟩
        rw [hne] at hr
        have h0 : indPoly G' ∅ r = 0 := hr.1
        rw [indPoly_empty] at h0
        norm_num at h0
  refine ⟨G', k, p, w, hG'_uni, hleaf_eq, hk1, hp0, hvw, hp_adj, hp_inj, hp_deg2, ⟨huw_ne, rfl⟩, hswap.1, ?_⟩
  -- Case split on whether there exists z adjacent to v (z != p (k-1), z != w) with NOT G.Adj z w
  by_cases hex_z : ∃ z : Fin n, G.Adj v z ∧ z ≠ p (k - 1) ∧ z ≠ w ∧ ¬ G.Adj z w
  · left
    rcases hex_z with ⟨z, hvz, hzkm1, hzw_ne, hzw_not⟩
    have hz_out : ∀ i ≤ k, z ≠ p i := hnb_v_not_path z hvz hzkm1
    have hz_in_UG' : z ∈ U_G' := by
      rw [hmem_UG']
      refine ⟨by rw [← hp0]; exact hz_out 0 (by omega), ?_, hzw_ne, ?_⟩
      · intro hadj
        rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hz_out 1 (by omega) (hu_nb z h1)
        · exact hzw_ne h2
        · exact huw_ne h1
      · intro hadj
        rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hzw_not (G.adj_symm h1)
        · exact huw_ne.symm h1
        · rw [← hp0] at h2; exact hz_out 0 (by omega) h2
    have hz_nmem_img : z ∉ U_G.image phi := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hx, hpx⟩
      rcases hUG_dichot x hx with ⟨i, hi, rfl⟩ | hxout
      · rw [hphi_path i hi] at hpx; exact hz_out (i + 2) (by omega) hpx.symm
      · rw [hphi_out x hxout] at hpx; subst hpx
        rw [hmem_UG] at hx; exact hx.2.1 hvz
    have hssub : U_G.image phi ⊂ U_G' := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, fun heq => hz_nmem_img (heq ▸ hz_in_UG')⟩
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact hphi_mem x hx
    exact hswap.2 ((indLe_of_embedding G U_G G' U_G' ⟨z, hz_in_UG'⟩ phi hphi_mem hphi_inj hphi_adj).2
      (Or.inl hssub))
  · right
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    push Not at hex_z
    -- Pick one z in (G.neighborFinset v).erase (p (k - 1)) other than w
    have hrem_card : 1 ≤ (((G.neighborFinset v).erase (p (k - 1))).erase w).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw_ne_km1, (SimpleGraph.mem_neighborFinset G _ _).mpr hvw⟩)]
      omega
    obtain ⟨z, hz_mem⟩ := Finset.card_pos.mp (by omega : 0 < (((G.neighborFinset v).erase (p (k - 1))).erase w).card)
    rw [Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz_mem
    rcases hz_mem with ⟨hzw_ne, hzkm1, hvz⟩
    have hzw_adj : G.Adj z w := hex_z z hvz hzkm1 hzw_ne
    -- Every neighbor y of v other than p (k-1), w must equal z (else G - vw - zw is connected with 2n-4 edges!)
    have huniq_z : ∀ y, G.Adj v y → y ≠ p (k - 1) → y ≠ w → y = z := by
      intro y hvy hykm1 hyw
      by_contra hyz
      have hyw_adj : G.Adj y w := hex_z y hvy hykm1 hyw
      set G1 := deleteEdge G v w
      have hG1_reach_vw : G1.Reachable v w := by
        have h1 : G1.Adj v y := ⟨hvy, fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hyw h; exact hvw_ne h⟩
        have h2 : G1.Adj y w := ⟨hyw_adj, fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩; exact G.ne_of_adj hvy h.symm; exact hyw h⟩
        exact (SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)
      have hG1_conn : G1.Connected := connected_deleteEdge_of_reachable G hG.1 hG1_reach_vw
      have hzw_G1 : G1.Adj z w := ⟨hzw_adj, fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩; exact G.ne_of_adj hvz h.symm; exact hzw_ne h⟩
      set G2 := deleteEdge G1 z w
      have hG2_reach_zw : G2.Reachable z w := by
        have h1 : G2.Adj z v := ⟨⟨G.adj_symm hvz, fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩; exact G.ne_of_adj hvz h.symm; exact hzw_ne h⟩,
          fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hvw_ne h; exact hzw_ne h⟩
        have h2 : G2.Adj v y := ⟨⟨hvy, fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hyw h; exact hvw_ne h⟩,
          fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩; exact G.ne_of_adj hvz h; exact hvw_ne h⟩
        have h3 : G2.Adj y w := ⟨⟨hyw_adj, fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩; exact G.ne_of_adj hvy h.symm; exact hyw h⟩,
          fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩; exact hyz h; exact hyw h⟩
        exact ((SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)).trans (SimpleGraph.Adj.reachable h3)
      have hG2_conn : G2.Connected := connected_deleteEdge_of_reachable G1 hG1_conn hG2_reach_zw
      have hle := dirEdgeCard_ge_of_connected (by omega) G2 hG2_conn
      have h1 : dirEdgeCard G1 + 2 = dirEdgeCard G := dirEdgeCard_deleteEdge G hvw
      have h2 : dirEdgeCard G2 + 2 = dirEdgeCard G1 := dirEdgeCard_deleteEdge G1 hzw_G1
      have hG2' : dirEdgeCard G = 2 * n := hG.2
      omega
    have hv_deg3 : G.degree v = 3 := by
      have hnb : G.neighborFinset v = {p (k - 1), w, z} := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hvy
          by_cases h1 : y = p (k - 1); · exact Or.inl h1
          by_cases h2 : y = w; · exact Or.inr (Or.inl h2)
          exact Or.inr (Or.inr (huniq_z y hvy h1 h2))
        · rintro (rfl | rfl | rfl)
          · exact hkm1_adj
          · exact hvw
          · exact hvz
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
        Finset.card_insert_of_notMem (by simp [hw_ne_km1.symm, hzkm1.symm]),
        Finset.card_pair hzw_ne.symm]
    -- Show G' is triangle-free!
    have hG'_tf : ∀ a b c : Fin n, G'.Adj a b → G'.Adj b c → ¬ G'.Adj a c := by
      intro a b c hab hbc hac
      -- First show u is not among a, b, c (since G'.neighborFinset u = {p 1, w} and NOT G'.Adj (p 1) w)
      have hp1w_not : ¬ G'.Adj (p 1) w := by
        rintro (⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
        · by_cases hk1' : k = 1
          · have hp1v : p 1 = v := by simp [v, hk1']
            rw [hp1v] at h1 h2; exact h2 (Or.inl ⟨rfl, rfl⟩)
          · rcases hpi_nb 1 (by omega) (by omega) w h1 with h3 | h3
            · exact hw_not_path 0 (by omega) h3
            · exact hw_not_path 2 (by omega) h3
        · rw [← hp0] at h1; have := hp_inj 1 (by omega) 0 (by omega) h1; omega
        · exact hw_not_path 1 (by omega) h1.symm
      have hu_nmem : u ≠ a ∧ u ≠ b ∧ u ≠ c := by
        have hno_u : ∀ x y, G'.Adj u x → G'.Adj u y → ¬ G'.Adj x y := by
          intro x y hux huy hxy
          have hnb_u : ∀ t, G'.Adj u t → t = p 1 ∨ t = w := by
            intro t ht
            rcases ht with ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩
            · exact Or.inl (hu_nb t h1)
            · exact Or.inr rfl
            · exact absurd h1 huw_ne
          rcases hnb_u x hux with rfl | rfl <;> rcases hnb_u y huy with rfl | rfl
          · exact G'.loopless.irrefl _ hxy
          · exact hp1w_not hxy
          · exact hp1w_not (G'.adj_symm hxy)
          · exact G'.loopless.irrefl _ hxy
        exact ⟨fun h => hno_u b c (h ▸ hab) (h ▸ hac) hbc,
               fun h => hno_u a c (h ▸ G'.adj_symm hab) (h ▸ hbc) hac,
               fun h => hno_u a b (h ▸ G'.adj_symm hac) (h ▸ G'.adj_symm hbc) hab⟩
      -- So a, b, c form a triangle in G1 = deleteEdge G v w = deleteEdge G' u w!
      set G1 := deleteEdge G v w
      have hG1_eq : G1 = deleteEdge G' u w := hdel_eq
      have toG1 : ∀ x y, x ≠ u → y ≠ u → G'.Adj x y → G1.Adj x y := by
        intro x y hxu hyu hxy
        rw [hG1_eq]
        exact ⟨hxy, fun h => by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hxu h1; exact hyu h2⟩
      have hab1 : G1.Adj a b := toG1 a b hu_nmem.1.symm hu_nmem.2.1.symm hab
      have hbc1 : G1.Adj b c := toG1 b c hu_nmem.2.1.symm hu_nmem.2.2.symm hbc
      have hac1 : G1.Adj a c := toG1 a c hu_nmem.1.symm hu_nmem.2.2.symm hac
      -- G1 is connected (v - z - w is a path in G1)
      have hG1_conn : G1.Connected := by
        have h1 : G1.Adj v z := ⟨hvz, fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hzw_ne h; exact hvw_ne h⟩
        have h2 : G1.Adj z w := ⟨hzw_adj, fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩; exact G.ne_of_adj hvz h.symm; exact hzw_ne h⟩
        exact connected_deleteEdge_of_reachable G hG.1 ((SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2))
      -- Deleting {a, b} from G1 leaves G2 connected (via a - c - b), with 2n - 4 directed edges!
      set G2 := deleteEdge G1 a b
      have hG2_reach : G2.Reachable a b := by
        have hne_ac : ¬((a = a ∧ c = b) ∨ (a = b ∧ c = a)) := fun h => by
          rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact G1.ne_of_adj hbc1 h.symm; exact G1.ne_of_adj hab1 h
        have hne_cb : ¬((c = a ∧ b = b) ∨ (c = b ∧ b = a)) := fun h => by
          rcases h with ⟨h, _⟩ | ⟨h, _⟩; exact G1.ne_of_adj hac1 h.symm; exact G1.ne_of_adj hbc1 h.symm
        have hac2 : G2.Adj a c := ⟨hac1, hne_ac⟩
        have hcb2 : G2.Adj c b := ⟨G1.adj_symm hbc1, hne_cb⟩
        exact (SimpleGraph.Adj.reachable hac2).trans (SimpleGraph.Adj.reachable hcb2)
      have hG2_conn : G2.Connected := connected_deleteEdge_of_reachable G1 hG1_conn hG2_reach
      have hle := dirEdgeCard_ge_of_connected (by omega) G2 hG2_conn
      have h1 : dirEdgeCard G1 + 2 = dirEdgeCard G := dirEdgeCard_deleteEdge G hvw
      have h2 : dirEdgeCard G2 + 2 = dirEdgeCard G1 := dirEdgeCard_deleteEdge G1 hab1
      have hG2' : dirEdgeCard G = 2 * n := hG.2
      omega
    exact ⟨hG'_tf, hv_deg3, z, hvz, hzw_adj, hzkm1, hzw_ne⟩


-- ============================================================================
-- Section 3C: Antisymmetry of indLe, I(D_n) = I(C_n), and Theorem 2.5
-- ============================================================================

private lemma indPoly_eq_of_indLe_antisymm {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (U_G : Finset V) (_hneG : U_G.Nonempty)
    (H : SimpleGraph W) (U_H : Finset W) (hneH : U_H.Nonempty)
    (h1 : indLe (indPoly G U_G) (indPoly H U_H))
    (h2 : indLe (indPoly H U_H) (indPoly G U_G)) :
    ∀ x : ℝ, indPoly G U_G x = indPoly H U_H x := by
  rcases h1 with ⟨rH, hrH, hle1⟩
  rcases h2 with ⟨rG, hrG, hle2⟩
  have hGH : rG ≤ rH := root_le_of_indLe G U_G H U_H hrG hrH ⟨rH, hrH, hle1⟩
  have hHG : rH ≤ rG := root_le_of_indLe H U_H G U_G hrH hrG ⟨rG, hrG, hle2⟩
  have hr_eq : rG = rH := le_antisymm hGH hHG
  rcases indPoly_has_greatest_root H U_H hneH with ⟨rH', hrH', _, hrH'_neg, _⟩
  have hrH_neg : rH < 0 := by rw [hrH.unique hrH']; exact hrH'_neg
  set P := indPolyP G U_G - indPolyP H U_H
  have hP_zero : P = 0 := by
    by_contra hne
    have hsub : Set.Icc rH 0 ⊆ (P.roots.toFinset : Set ℝ) := by
      intro x hx
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot.def, P, Polynomial.eval_sub, eval_indPolyP]
      have hle_a : indPoly H U_H x ≤ indPoly G U_G x := hle1 x hx
      have hle_b : indPoly G U_G x ≤ indPoly H U_H x := hle2 x (by rw [hr_eq]; exact hx)
      linarith
    exact (Set.Icc_infinite hrH_neg) ((P.roots.toFinset.finite_toSet).subset hsub)
  have hpoly_eq : indPolyP G U_G = indPolyP H U_H := sub_eq_zero.mp hP_zero
  intro x
  rw [← eval_indPolyP, ← eval_indPolyP, hpoly_eq]

private lemma indPoly_congr_hasShapeG {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : hasShapeG G H) : ∀ x : ℝ, indPoly G Finset.univ x = indPoly H Finset.univ x := by
  rcases h with ⟨e, he⟩
  intro x
  exact indPoly_congr_bij G H Finset.univ Finset.univ e
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ hab => e.injective hab)
    (fun y _ => ⟨e.symm y, Finset.mem_univ _, e.apply_symm_apply y⟩)
    (fun u _ v _ => he u v) x

private lemma indPoly_triPath_eq_cycle {n : ℕ} (hn : 3 ≤ n) :
    ∀ x : ℝ, indPoly (triPathGraph n) Finset.univ x = indPoly (cycleGraph n) Finset.univ x := by
  by_cases hn3 : n = 3
  · subst hn3
    intro x
    apply indPoly_congr_bij (triPathGraph 3) (cycleGraph 3) Finset.univ Finset.univ id
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => h) (fun y _ => ⟨y, Finset.mem_univ _, rfl⟩)
    intro u _ v _
    fin_cases u <;> fin_cases v <;> simp [triPathGraph, cycleGraph, undirectedRel]
  · have hn4 : 4 ≤ n := by omega
    let v0 : Fin n := ⟨0, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    let vn1 : Fin n := ⟨n - 1, by omega⟩
    have h02 : (triPathGraph n).Adj v0 v2 := Or.inl (Or.inr ⟨rfl, rfl⟩)
    have h0n : (cycleGraph n).Adj v0 vn1 :=
      ⟨by intro h; have := congrArg Fin.val h; dsimp [v0, vn1] at this; omega,
       Or.inr (Or.inr ⟨by dsimp [vn1]; omega, rfl⟩)⟩
    have hdel_eq : deleteEdge (triPathGraph n) v0 v2 = deleteEdge (cycleGraph n) v0 vn1 := by
      ext i j
      simp only [deleteEdge, triPathGraph, cycleGraph, undirectedRel, Fin.ext_iff, v0, v2, vn1]
      constructor
      · rintro ⟨h1 | h1, hne⟩
        · rcases h1 with hij | ⟨hi, hj⟩
          · exact ⟨⟨by omega, Or.inl (Or.inl hij)⟩, by omega⟩
          · exfalso; exact hne (Or.inl ⟨hi, hj⟩)
        · rcases h1 with hji | ⟨hj, hi⟩
          · exact ⟨⟨by omega, Or.inr (Or.inl hji)⟩, by omega⟩
          · exfalso; exact hne (Or.inr ⟨hi, hj⟩)
      · rintro ⟨⟨hne_ij, h1 | h1⟩, hne⟩
        · rcases h1 with hij | ⟨hi, hj⟩
          · exact ⟨Or.inl (Or.inl hij), by omega⟩
          · exfalso; exact hne (Or.inr ⟨by omega, by omega⟩)
        · rcases h1 with hji | ⟨hj, hi⟩
          · exact ⟨Or.inr (Or.inl hji), by omega⟩
          · exfalso; exact hne (Or.inl ⟨by omega, by omega⟩)
    set S1 := Finset.univ \ (closedNbhd (triPathGraph n) Finset.univ v0 ∪ closedNbhd (triPathGraph n) Finset.univ v2)
    set S2 := Finset.univ \ (closedNbhd (cycleGraph n) Finset.univ v0 ∪ closedNbhd (cycleGraph n) Finset.univ vn1)
    have hS1 : ∀ a : Fin n, a ∈ S1 ↔ 4 ≤ a.val := by
      intro a
      simp only [S1, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        closedNbhd, Finset.mem_filter, triPathGraph, undirectedRel, v0, v2, Fin.ext_iff]
      omega
    have hS2 : ∀ a : Fin n, a ∈ S2 ↔ 2 ≤ a.val ∧ a.val + 2 < n := by
      intro a
      have ha_lt := a.isLt
      simp only [S2, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        closedNbhd, Finset.mem_filter, cycleGraph, undirectedRel, ne_eq, Fin.ext_iff]
      dsimp only [v0, vn1]
      omega
    let f : Fin n → Fin n := fun a => ⟨(a.val - 2) % n, Nat.mod_lt _ (by omega)⟩
    have hf_val : ∀ a ∈ S1, (f a).val = a.val - 2 := by
      intro a ha
      rw [hS1] at ha
      dsimp [f]
      exact Nat.mod_eq_of_lt (by omega)
    have hS_eq : ∀ x : ℝ, indPoly (triPathGraph n) S1 x = indPoly (cycleGraph n) S2 x := by
      intro x
      apply indPoly_congr_bij (triPathGraph n) (cycleGraph n) S1 S2 f
      · intro a ha
        rw [hS2, hf_val a ha]
        rw [hS1] at ha
        omega
      · intro a ha b hb hab
        have h1 := hf_val a ha; have h2 := hf_val b hb
        rw [Finset.mem_coe, hS1] at ha hb
        have := congrArg Fin.val hab
        exact Fin.ext (by omega)
      · intro b hb
        rw [hS2] at hb
        refine ⟨⟨b.val + 2, by omega⟩, (hS1 _).mpr (by dsimp only; omega), Fin.ext ?_⟩
        dsimp [f]
        have : (b.val + 2 - 2) % n = b.val := by
          rw [Nat.add_sub_cancel]; exact Nat.mod_eq_of_lt b.isLt
        exact this
      · intro a ha b hb
        have hfa := hf_val a ha; have hfb := hf_val b hb
        rw [hS1] at ha hb
        simp only [triPathGraph, cycleGraph, undirectedRel]
        omega
    intro x
    have h1 := indPoly_delete_edge (triPathGraph n) Finset.univ (Finset.mem_univ v0) (Finset.mem_univ v2) h02 x
    have h2 := indPoly_delete_edge (cycleGraph n) Finset.univ (Finset.mem_univ v0) (Finset.mem_univ vn1) h0n x
    rw [hdel_eq] at h1
    have h3 := hS_eq x
    dsimp only [S1, S2] at h3
    rw [h3] at h1
    linarith

private lemma cycleGraph_degree {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).degree i = 2 := by
  let prev : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  let next : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hprev_val : prev.val = if i.val = 0 then n - 1 else i.val - 1 := by
    have hi_lt := i.isLt
    dsimp [prev]
    split_ifs with hi0
    · rw [hi0, zero_add]; exact Nat.mod_eq_of_lt (by omega : n - 1 < n)
    · have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
  have hnext_val : next.val = if i.val + 1 = n then 0 else i.val + 1 := by
    have hi_lt := i.isLt
    dsimp [next]
    split_ifs with hin
    · rw [hin, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hne : prev ≠ next := by
    intro h
    have hv := congrArg Fin.val h
    rw [hprev_val, hnext_val] at hv
    split_ifs at hv <;> omega
  have hnb : (cycleGraph n).neighborFinset i = {prev, next} := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    rw [SimpleGraph.mem_neighborFinset, hprev_val, hnext_val]
    simp only [cycleGraph, undirectedRel]
    have hi_lt := i.isLt; have hj_lt := j.isLt
    split_ifs <;> omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]

private lemma degree_eq_of_hasShapeG {n : ℕ} {G H : SimpleGraph (Fin n)}
    (e : Fin n ≃ Fin n) (he : ∀ i j, G.Adj i j ↔ H.Adj (e i) (e j)) (v : Fin n) :
    G.degree v = H.degree (e v) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun x _ => e x)
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    exact (he v x).mp hx
  · intro x _ y _ hxy; exact e.injective hxy
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [SimpleGraph.mem_neighborFinset, he, e.apply_symm_apply]
    exact hy

-- Theorem 2.5 + lower bound C_n ⪯ G by induction on leafCount G
private lemma cycle_le_unicyclic_and_eq {n : ℕ} (hn : 3 ≤ n) :
    ∀ m : ℕ, ∀ G : SimpleGraph (Fin n), isUnicyclic G → leafCount G = m →
      indLe (indPoly (cycleGraph n) Finset.univ) (indPoly G Finset.univ) ∧
      ((∀ x : ℝ, indPoly G Finset.univ x = indPoly (cycleGraph n) Finset.univ x) →
        hasShapeG G (cycleGraph n) ∨ hasShapeG G (triPathGraph n)) := by
  intro m
  induction m with
  | zero =>
    intro G hG hm
    have hno_leaf : ∀ v : Fin n, G.degree v ≠ 1 := by
      intro v hv
      have hmem : v ∈ Finset.univ.filter (fun x : Fin n => G.degree x = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      have hpos : 0 < leafCount G := Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    have hreg := two_regular_of_no_leaf hn hG hno_leaf
    have hiso : hasShapeG G (cycleGraph n) := connected_two_regular_iso_cycle hn hG.1 hreg
    have hpoly := indPoly_congr_hasShapeG hiso
    have hle : indLe (indPoly (cycleGraph n) Finset.univ) (indPoly G Finset.univ) := by
      have hfun : indPoly G Finset.univ = indPoly (cycleGraph n) Finset.univ := funext hpoly
      rw [hfun]
      exact indLe_refl_graph (cycleGraph n) Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact ⟨hle, fun _ => Or.inl hiso⟩
  | succ m ih =>
    intro G hG hm
    have hpos : 0 < leafCount G := by omega
    obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp hpos
    have hu : G.degree u = 1 := (Finset.mem_filter.mp hu_mem).2
    rcases swing_step hn G hG u hu with
      ⟨G', k, p, w, hG'_uni, hleaf', hk1, hp0, hvw, hp_adj, hp_inj, hp_deg2, ⟨huw_ne, hG'_eq⟩, hle_G'G, hcase⟩
    have hm' : leafCount G' = m := by omega
    rcases ih G' hG'_uni hm' with ⟨hle_CG', heq_G'⟩
    have hle_CG : indLe (indPoly (cycleGraph n) Finset.univ) (indPoly G Finset.univ) :=
      indLe_trans_graph (cycleGraph n) Finset.univ G' Finset.univ G Finset.univ hle_CG' hle_G'G
    refine ⟨hle_CG, ?_⟩
    intro hsame
    rcases hcase with hlt_G'G | ⟨hG'_tf, hv_deg3, z, hvz, hzw_adj, hzkm1, hzw_ne⟩
    · exfalso
      have hlt_CG : indLt (indPoly (cycleGraph n) Finset.univ) (indPoly G Finset.univ) :=
        indLe_indLt_trans_graph (cycleGraph n) Finset.univ G' Finset.univ G Finset.univ hle_CG' hlt_G'G
      exact indLt_imp_ne G Finset.univ ⟨u, Finset.mem_univ u⟩ hlt_CG hsame
    · have hle_G'C : indLe (indPoly G' Finset.univ) (indPoly (cycleGraph n) Finset.univ) := by
        have hfun : indPoly G Finset.univ = indPoly (cycleGraph n) Finset.univ := funext hsame
        rwa [← hfun]
      have hsame_G' : ∀ x : ℝ, indPoly G' Finset.univ x = indPoly (cycleGraph n) Finset.univ x :=
        indPoly_eq_of_indLe_antisymm G' Finset.univ ⟨u, Finset.mem_univ u⟩
          (cycleGraph n) Finset.univ ⟨u, Finset.mem_univ u⟩ hle_G'C hle_CG'
      have hshape_G' := heq_G' hsame_G'
      -- triPathGraph n always contains triangle 0-1-2, impossible since G' is triangle-free
      have hnot_triPath : ¬ hasShapeG G' (triPathGraph n) := by
        rintro ⟨e, he⟩
        let a := e.symm ⟨0, by omega⟩
        let b := e.symm ⟨1, by omega⟩
        let c := e.symm ⟨2, by omega⟩
        have hab : G'.Adj a b := (he a b).mpr (by simp [a, b, triPathGraph, undirectedRel])
        have hbc : G'.Adj b c := (he b c).mpr (by simp [b, c, triPathGraph, undirectedRel])
        have hac : G'.Adj a c := (he a c).mpr (by simp [a, c, triPathGraph, undirectedRel])
        exact hG'_tf a b c hab hbc hac
      have hiso_C : hasShapeG G' (cycleGraph n) := hshape_G'.resolve_right hnot_triPath
      rcases hiso_C with ⟨eC, heC⟩
      -- Also n >= 4 (since cycleGraph 3 has a triangle)
      have hn4 : 4 ≤ n := by
        by_contra hlt
        have hn3 : n = 3 := by omega
        subst hn3
        let a := eC.symm ⟨0, by omega⟩
        let b := eC.symm ⟨1, by omega⟩
        let c := eC.symm ⟨2, by omega⟩
        have hab : G'.Adj a b := (heC a b).mpr (by simp [a, b, cycleGraph, undirectedRel])
        have hbc : G'.Adj b c := (heC b c).mpr (by simp [b, c, cycleGraph, undirectedRel])
        have hac : G'.Adj a c := (heC a c).mpr (by simp [a, c, cycleGraph, undirectedRel])
        exact hG'_tf a b c hab hbc hac
      -- Every vertex of G' has degree 2
      have hdeg_G'2 : ∀ x : Fin n, G'.degree x = 2 := by
        intro x
        rw [degree_eq_of_hasShapeG eC heC x, cycleGraph_degree hn]
      set v := p k
      -- Establish G.degree w = 2 and G.degree z = 2
      have hu_nb : ∀ x, G.Adj u x → x = p 1 := by
        intro x hx
        have h1 : G.Adj u (p 1) := by rw [← hp0]; exact hp_adj 0 (by omega)
        by_contra hne
        have hsub : {p 1, x} ⊆ G.neighborFinset u := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset G _ _).mpr ‹_›
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair (Ne.symm hne), SimpleGraph.card_neighborFinset_eq_degree, hu] at hle
        omega
      have hpi_nb : ∀ i, 0 < i → i < k → ∀ x, G.Adj (p i) x → x = p (i - 1) ∨ x = p (i + 1) := by
        intro i hi hik x hx
        have h1 : G.Adj (p i) (p (i - 1)) := by
          have := hp_adj (i - 1) (by omega)
          rw [Nat.sub_add_cancel hi] at this; exact G.adj_symm this
        have h2 : G.Adj (p i) (p (i + 1)) := hp_adj i hik
        have hne12 : p (i - 1) ≠ p (i + 1) := fun h => by
          have := hp_inj (i - 1) (by omega) (i + 1) (by omega) h; omega
        have hsub : {p (i - 1), p (i + 1)} ⊆ G.neighborFinset (p i) := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset G _ _).mpr ‹_›
        have heq : {p (i - 1), p (i + 1)} = G.neighborFinset (p i) :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_pair hne12, SimpleGraph.card_neighborFinset_eq_degree, hp_deg2 i hi hik])
        have hxmem : x ∈ ({p (i - 1), p (i + 1)} : Finset (Fin n)) := by
          rw [heq]; exact (SimpleGraph.mem_neighborFinset G _ _).mpr hx
        simpa using hxmem
      have hvw_ne : v ≠ w := G.ne_of_adj hvw
      have hvz_ne : v ≠ z := G.ne_of_adj hvz
      have huz_ne : u ≠ z := by
        intro h
        subst h
        have hv1 := hu_nb v (G.adj_symm hvz)
        have hk1' : k = 1 := hp_inj k le_rfl 1 (by omega) hv1
        have : p (k - 1) = u := by rw [hk1']; exact hp0
        exact hzkm1 this.symm
      have huw_not_adj : ¬ G.Adj u w := by
        intro h
        have hw1 := hu_nb w h
        by_cases hk1' : k = 1
        · rw [← hk1'] at hw1; exact hvw_ne hw1.symm
        · have : G.Adj v (p 1) := hw1 ▸ hvw
          rcases hpi_nb 1 (by omega) (by omega) v (G.adj_symm this) with h1 | h1
          · have := hp_inj k le_rfl 0 (by omega) h1; omega
          · have := hp_inj k le_rfl 2 (by omega) h1
            have hk2 : k = 2 := this
            have hkm1_eq : p (k - 1) = p 1 := by rw [hk2]
            -- Wait: if w = p 1 and k = 2, then w = p (k - 1), impossible since G' = swingGraph G v w u and G.Adj v w...
            -- Actually check directly: if w = p 1 then G'.Adj u w is already in G, so G'.degree u = 1 != 2!
            have hnb_u : G'.neighborFinset u = {p 1} := by
              ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
              rw [hG'_eq]; simp only [swingGraph]
              constructor
              · rintro (⟨hx, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩)
                · exact hu_nb x hx
                · exact hw1
                · exact absurd h0 huw_ne
              · rintro rfl; exact Or.inr (Or.inl ⟨trivial, hw1.symm⟩)
            have hdu := hdeg_G'2 u
            rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_u, Finset.card_singleton] at hdu
            omega
      have hdeg_z : G.degree z = 2 := by
        have hnb : G'.neighborFinset z = G.neighborFinset z := by
          ext x; simp only [SimpleGraph.mem_neighborFinset]
          rw [hG'_eq]; simp only [swingGraph]
          constructor
          · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
            · exact h1
            · exact absurd h1.symm huz_ne
            · exact absurd h1 hzw_ne
          · intro h1; left; refine ⟨h1, ?_⟩
            rintro (⟨h2, _⟩ | ⟨h2, _⟩)
            · exact hvz_ne.symm h2
            · exact hzw_ne h2
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hnb,
          SimpleGraph.card_neighborFinset_eq_degree, hdeg_G'2 z]
      have hdeg_w : G.degree w = 2 := by
        have hnb : G'.neighborFinset w = insert u ((G.neighborFinset w).erase v) := by
          ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
          rw [hG'_eq]; simp only [swingGraph]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩)
            · exact Or.inr ⟨fun h => h2 (Or.inr ⟨trivial, h⟩), h1⟩
            · exact absurd h1.symm huw_ne
            · exact Or.inl rfl
          · rintro (rfl | ⟨hne, h1⟩)
            · exact Or.inr (Or.inr ⟨trivial, rfl⟩)
            · left; refine ⟨h1, ?_⟩
              rintro (⟨h2, _⟩ | ⟨_, h2⟩)
              · exact hvw_ne.symm h2
              · exact hne h2
        have hu_nmem : u ∉ (G.neighborFinset w).erase v := by
          simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          intro h; exact huw_not_adj (G.adj_symm h.2)
        have hv_mem : v ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hvw)
        have hdw' := hdeg_G'2 w
        have hpos_w : 1 ≤ G.degree w := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, hv_mem⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem hu_nmem,
          Finset.card_erase_of_mem hv_mem, SimpleGraph.card_neighborFinset_eq_degree] at hdw'
        omega
      -- Neighbors of z are {v, w}, neighbors of w are {v, z}, neighbors of v are {p (k-1), w, z}
      have hz_nb : ∀ x, G.Adj z x → x = v ∨ x = w := by
        intro x hx
        have hsub : {v, w} ⊆ G.neighborFinset z := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hvz)
          · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hzw_adj
        have heq : {v, w} = G.neighborFinset z :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_pair hvw_ne, SimpleGraph.card_neighborFinset_eq_degree, hdeg_z])
        have hxmem : x ∈ ({v, w} : Finset (Fin n)) := by
          rw [heq]; exact (SimpleGraph.mem_neighborFinset G _ _).mpr hx
        simpa using hxmem
      have hw_nb : ∀ x, G.Adj w x → x = v ∨ x = z := by
        intro x hx
        have hsub : {v, z} ⊆ G.neighborFinset w := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hvw)
          · exact (SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hzw_adj)
        have heq : {v, z} = G.neighborFinset w :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_pair hvz_ne, SimpleGraph.card_neighborFinset_eq_degree, hdeg_w])
        have hxmem : x ∈ ({v, z} : Finset (Fin n)) := by
          rw [heq]; exact (SimpleGraph.mem_neighborFinset G _ _).mpr hx
        simpa using hxmem
      have hw_ne_km1 : w ≠ p (k - 1) := by
        intro h
        have hkm1_adj : G.Adj v (p (k - 1)) := by
          have := hp_adj (k - 1) (by omega)
          rw [Nat.sub_add_cancel hk1] at this; exact G.adj_symm this
        -- If w = p (k - 1), then z is adjacent to p (k - 1) = w; if k = 1, w = p 0 = u contradicting huw_ne
        by_cases hk1' : k = 1
        · rw [hk1'] at h; exact huw_ne (hp0.symm.trans h.symm)
        · have : G.Adj (p (k - 1)) (p (k - 2)) := by
            have := hp_adj (k - 2) (by omega)
            have hsub : k - 2 + 1 = k - 1 := by omega
            rw [hsub] at this; exact G.adj_symm this
          rw [← h] at this
          rcases hw_nb (p (k - 2)) this with h1 | h1
          · have := hp_inj (k - 2) (by omega) k le_rfl h1; omega
          · rw [← h1] at hvz
            -- v = p k adj to p (k - 2) and p (k - 1) = w, so z = p (k - 2), wait: G.degree (p (k-2)) = 2 if k >= 3 or 1 if k = 2
            by_cases hk2 : k = 2
            · rw [hk2] at h1; exact huz_ne (hp0.symm.trans h1)
            · have h3 : G.Adj (p (k - 2)) (p (k - 3)) := by
                have := hp_adj (k - 3) (by omega)
                have hsub : k - 3 + 1 = k - 2 := by omega
                rw [hsub] at this; exact G.adj_symm this
              rw [h1] at h3
              rcases hz_nb (p (k - 3)) h3 with h4 | h4
              · have := hp_inj (k - 3) (by omega) k le_rfl h4; omega
              · rw [h] at h4; have := hp_inj (k - 3) (by omega) (k - 1) (by omega) h4; omega
      have hkm1_adj : G.Adj v (p (k - 1)) := by
        have := hp_adj (k - 1) (by omega)
        rw [Nat.sub_add_cancel hk1] at this; exact G.adj_symm this
      have hv_nb : ∀ x, G.Adj v x → x = p (k - 1) ∨ x = w ∨ x = z := by
        intro x hx
        have hsub : {p (k - 1), w, z} ⊆ G.neighborFinset v := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hkm1_adj
          · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hvw
          · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hvz
        have heq : {p (k - 1), w, z} = G.neighborFinset v :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_insert_of_notMem (by simp [hw_ne_km1.symm, hzkm1.symm]),
              Finset.card_pair hzw_ne.symm, SimpleGraph.card_neighborFinset_eq_degree, hv_deg3])
        have hxmem : x ∈ ({p (k - 1), w, z} : Finset (Fin n)) := by
          rw [heq]; exact (SimpleGraph.mem_neighborFinset G _ _).mpr hx
        simpa using hxmem
      -- z and w are not on the path p 0 .. p k
      have hz_not_path : ∀ i ≤ k, z ≠ p i := by
        intro i hi hzi
        by_cases hi0 : i = 0
        · subst hi0; exact huz_ne (hp0.symm.trans hzi.symm)
        · by_cases hik : i = k
          · subst hik; exact hvz_ne hzi.symm
          · rcases hpi_nb i (by omega) (by omega) v (hzi ▸ G.adj_symm hvz) with h1 | h1
            · have := hp_inj k le_rfl (i - 1) (by omega) h1; omega
            · have := hp_inj k le_rfl (i + 1) (by omega) h1
              have : i = k - 1 := by omega
              rw [this] at hzi; exact hzkm1 hzi
      have hw_not_path : ∀ i ≤ k, w ≠ p i := by
        intro i hi hwi
        by_cases hi0 : i = 0
        · subst hi0; exact huw_ne (hp0.symm.trans hwi.symm)
        · by_cases hik : i = k
          · subst hik; exact hvw_ne hwi.symm
          · rcases hpi_nb i (by omega) (by omega) v (hwi ▸ G.adj_symm hvw) with h1 | h1
            · have := hp_inj k le_rfl (i - 1) (by omega) h1; omega
            · have := hp_inj k le_rfl (i + 1) (by omega) h1
              have : i = k - 1 := by omega
              rw [this] at hwi; exact hw_ne_km1 hwi
      -- S = {z, w} ∪ {p 0, ..., p k} is closed under G.Adj, so S = Finset.univ
      let S : Finset (Fin n) := insert z (insert w ((Finset.range (k + 1)).image p))
      have hS_closed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S := by
        intro x hx y hxy
        simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx ⊢
        rcases hx with rfl | rfl | ⟨i, hi, rfl⟩
        · rcases hz_nb y hxy with rfl | rfl
          · exact Or.inr (Or.inr ⟨k, by omega, rfl⟩)
          · exact Or.inr (Or.inl rfl)
        · rcases hw_nb y hxy with rfl | rfl
          · exact Or.inr (Or.inr ⟨k, by omega, rfl⟩)
          · exact Or.inl rfl
        · by_cases hi0 : i = 0
          · subst hi0
            have := hu_nb y (by rw [← hp0]; exact hxy)
            exact Or.inr (Or.inr ⟨1, by omega, this.symm⟩)
          · by_cases hik : i = k
            · rw [hik] at hxy
              rcases hv_nb y hxy with rfl | rfl | rfl
              · exact Or.inr (Or.inr ⟨k - 1, by omega, rfl⟩)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
            · rcases hpi_nb i (by omega) (by omega) y hxy with rfl | rfl
              · exact Or.inr (Or.inr ⟨i - 1, by omega, rfl⟩)
              · exact Or.inr (Or.inr ⟨i + 1, by omega, rfl⟩)
      have hS_univ : S = Finset.univ := by
        have hwalk : ∀ {a b : Fin n}, G.Walk a b → a ∈ S → b ∈ S := by
          intro a b walk
          induction walk with
          | nil => exact id
          | @cons a b c hab _ ihw =>
            intro ha; exact ihw (hS_closed a ha b hab)
        ext y
        simp only [Finset.mem_univ, iff_true]
        obtain ⟨walk⟩ := hG.1 z y
        exact hwalk walk (Finset.mem_insert_self z _)
      have hS_card : S.card = k + 3 := by
        have himg : ((Finset.range (k + 1)).image p).card = k + 1 := by
          rw [Finset.card_image_of_injOn (fun a ha b hb h => by
            simp only [Finset.mem_coe, Finset.mem_range] at ha hb
            exact hp_inj a (by omega) b (by omega) h), Finset.card_range]
        have hw_nmem : w ∉ (Finset.range (k + 1)).image p := by
          simp only [Finset.mem_image, Finset.mem_range]; rintro ⟨i, hi, h⟩
          exact hw_not_path i (by omega) h.symm
        have hz_nmem : z ∉ insert w ((Finset.range (k + 1)).image p) := by
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
          rintro (h | ⟨i, hi, h⟩)
          · exact hzw_ne h
          · exact hz_not_path i (by omega) h.symm
        simp only [S, Finset.card_insert_of_notMem hz_nmem, Finset.card_insert_of_notMem hw_nmem, himg]
      have hnk : n = k + 3 := by
        have h1 : S.card = n := by rw [hS_univ, Finset.card_univ, Fintype.card_fin]
        omega
      -- Construct isomorphism e_inv : Fin n -> Fin n from triPathGraph n to G
      let f : Fin n → Fin n := fun j =>
        if j.val = 0 then z
        else if j.val = 1 then w
        else p (n - 1 - j.val)
      have hf_inj : Function.Injective f := by
        intro a b hab
        dsimp only [f] at hab
        split_ifs at hab with ha0 hb0 ha1 hb1 hb0' hb1'
        · exact Fin.ext (by omega)
        · exact absurd hab hzw_ne
        · exact absurd hab (hz_not_path (n - 1 - b.val) (by omega))
        · exact absurd hab.symm hzw_ne
        · exact Fin.ext (by omega)
        · exact absurd hab (hw_not_path (n - 1 - b.val) (by omega))
        · exact absurd hab.symm (hz_not_path (n - 1 - a.val) (by omega))
        · exact absurd hab.symm (hw_not_path (n - 1 - a.val) (by omega))
        · have := hp_inj (n - 1 - a.val) (by omega) (n - 1 - b.val) (by omega) hab
          exact Fin.ext (by omega)
      let eInv : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      have heInv_adj : ∀ a b : Fin n, G.Adj (eInv a) (eInv b) ↔ (triPathGraph n).Adj a b := by
        intro a b
        change G.Adj (f a) (f b) ↔ (triPathGraph n).Adj a b
        have htri_iff : (triPathGraph n).Adj a b ↔
            a.val + 1 = b.val ∨ b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2) := by
          simp only [triPathGraph, undirectedRel]; tauto
        rw [htri_iff]
        dsimp only [f]
        split_ifs with ha0 hb0 ha1 hb1 hb0' hb1'
        · exact ⟨fun h => absurd h (G.loopless.irrefl _), by omega⟩
        · exact ⟨fun _ => Or.inl (by omega), fun _ => hzw_adj⟩
        · constructor
          · intro h
            rcases hz_nb _ h with h1 | h1
            · have := hp_inj (n - 1 - b.val) (by omega) k le_rfl h1; right; right; left; omega
            · exact absurd h1.symm (hw_not_path (n - 1 - b.val) (by omega))
          · intro h
            have hb2 : b.val = 2 := by omega
            have hidx : n - 1 - b.val = k := by omega
            rw [hidx]; exact G.adj_symm hvz
        · exact ⟨fun _ => Or.inr (Or.inl (by omega)), fun _ => G.adj_symm hzw_adj⟩
        · exact ⟨fun h => absurd h (G.loopless.irrefl _), by omega⟩
        · constructor
          · intro h
            rcases hw_nb _ h with h1 | h1
            · have := hp_inj (n - 1 - b.val) (by omega) k le_rfl h1; left; omega
            · exact absurd h1.symm (hz_not_path (n - 1 - b.val) (by omega))
          · intro h
            have hb2 : b.val = 2 := by omega
            have hidx : n - 1 - b.val = k := by omega
            rw [hidx]; exact G.adj_symm hvw
        · constructor
          · intro h
            rcases hz_nb _ (G.adj_symm h) with h1 | h1
            · have := hp_inj (n - 1 - a.val) (by omega) k le_rfl h1; right; right; right; omega
            · exact absurd h1.symm (hw_not_path (n - 1 - a.val) (by omega))
          · intro h
            have ha2 : a.val = 2 := by omega
            have hidx : n - 1 - a.val = k := by omega
            rw [hidx]; exact hvz
        · constructor
          · intro h
            rcases hw_nb _ (G.adj_symm h) with h1 | h1
            · have := hp_inj (n - 1 - a.val) (by omega) k le_rfl h1; right; left; omega
            · exact absurd h1.symm (hz_not_path (n - 1 - a.val) (by omega))
          · intro h
            have ha2 : a.val = 2 := by omega
            have hidx : n - 1 - a.val = k := by omega
            rw [hidx]; exact hvw
        · set ia := n - 1 - a.val
          set ib := n - 1 - b.val
          constructor
          · intro h
            by_cases hia0 : ia = 0
            · rw [hia0, hp0] at h
              have := hu_nb (p ib) h
              have := hp_inj ib (by omega) 1 (by omega) this
              right; left; omega
            · by_cases hiak : ia = k
              · rw [hiak] at h
                rcases hv_nb (p ib) h with h1 | h1 | h1
                · have := hp_inj ib (by omega) (k - 1) (by omega) h1
                  left; omega
                · exact absurd h1.symm (hw_not_path ib (by omega))
                · exact absurd h1.symm (hz_not_path ib (by omega))
              · rcases hpi_nb ia (by omega) (by omega) (p ib) h with h1 | h1
                · have := hp_inj ib (by omega) (ia - 1) (by omega) h1
                  left; omega
                · have := hp_inj ib (by omega) (ia + 1) (by omega) h1
                  right; left; omega
          · intro h
            have hcases : ib + 1 = ia ∨ ia + 1 = ib := by omega
            rcases hcases with h1 | h1
            · rw [← h1]; exact G.adj_symm (hp_adj ib (by omega))
            · rw [← h1]; exact hp_adj ia (by omega)
      right
      refine ⟨eInv.symm, fun i j => ?_⟩
      have h := heInv_adj (eInv.symm i) (eInv.symm j)
      simpa using h


-- ============================================================================
-- Section 4: Upper bound G ⪯ U_n, n = 3, 4 cases, and final bridge
-- ============================================================================

private lemma triLeavesGraph_isUnicyclic {n : ℕ} (hn : 3 ≤ n) :
    isUnicyclic (triLeavesGraph n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  have hconn : (triLeavesGraph n).Connected := by
    refine SimpleGraph.Connected.mk fun a b => ?_
    have hreach0 : ∀ x : Fin n, (triLeavesGraph n).Reachable v0 x := by
      intro x
      by_cases hx0 : x.val = 0
      · have : x = v0 := Fin.ext hx0; rw [this]
      · exact SimpleGraph.Adj.reachable (Or.inl (Or.inl ⟨rfl, by omega⟩))
    exact (hreach0 a).symm.trans (hreach0 b)
  have hdeg0 : (triLeavesGraph n).degree v0 = n - 1 := by
    have hnb : (triLeavesGraph n).neighborFinset v0 = Finset.univ.erase v0 := by
      ext x
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, triLeavesGraph, undirectedRel, ne_eq, Fin.ext_iff]
      dsimp only [v0]; omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hdeg1 : (triLeavesGraph n).degree v1 = 2 := by
    have hnb : (triLeavesGraph n).neighborFinset v1 = {v0, v2} := by
      ext x
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton, triLeavesGraph, undirectedRel, Fin.ext_iff]
      dsimp only [v0, v1, v2]; omega
    have hne : v0 ≠ v2 := by intro h; have := congrArg Fin.val h; dsimp [v0, v2] at this; omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]
  have hdeg2 : (triLeavesGraph n).degree v2 = 2 := by
    have hnb : (triLeavesGraph n).neighborFinset v2 = {v0, v1} := by
      ext x
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton, triLeavesGraph, undirectedRel, Fin.ext_iff]
      dsimp only [v0, v1, v2]; omega
    have hne : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]
  have hdeg_ge3 : ∀ x : Fin n, 3 ≤ x.val → (triLeavesGraph n).degree x = 1 := by
    intro x hx
    have hnb : (triLeavesGraph n).neighborFinset x = {v0} := by
      ext y
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_singleton, triLeavesGraph, undirectedRel, Fin.ext_iff]
      dsimp only [v0]; omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  refine ⟨hconn, ?_⟩
  rw [dirEdgeCard_eq_sum_deg]
  have hsum : ∑ x : Fin n, (triLeavesGraph n).degree x =
      (triLeavesGraph n).degree v0 + (triLeavesGraph n).degree v1 + (triLeavesGraph n).degree v2 +
      ∑ x ∈ ((Finset.univ.erase v0).erase v1).erase v2, (triLeavesGraph n).degree x := by
    have hv0 : v0 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hv1 : v1 ∈ (Finset.univ : Finset (Fin n)).erase v0 :=
      Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega, Finset.mem_univ _⟩
    have hv2 : v2 ∈ ((Finset.univ : Finset (Fin n)).erase v0).erase v1 :=
      Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [v1, v2] at this; omega,
        Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [v0, v2] at this; omega, Finset.mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ _ hv0, ← Finset.add_sum_erase _ _ hv1, ← Finset.add_sum_erase _ _ hv2]
    omega
  have hrest : ∑ x ∈ ((Finset.univ.erase v0).erase v1).erase v2, (triLeavesGraph n).degree x = n - 3 := by
    have h1 : ∀ x ∈ ((Finset.univ.erase v0).erase v1).erase v2, (triLeavesGraph n).degree x = 1 := by
      intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff] at hx
      dsimp only [v0, v1, v2] at hx
      exact hdeg_ge3 x (by omega)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    have hv0 : v0 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hv1 : v1 ∈ (Finset.univ : Finset (Fin n)).erase v0 :=
      Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega, Finset.mem_univ _⟩
    have hv2 : v2 ∈ ((Finset.univ : Finset (Fin n)).erase v0).erase v1 :=
      Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [v1, v2] at this; omega,
        Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [v0, v2] at this; omega, Finset.mem_univ _⟩⟩
    rw [Finset.card_erase_of_mem hv2, Finset.card_erase_of_mem hv1, Finset.card_erase_of_mem hv0,
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [hsum, hdeg0, hdeg1, hdeg2, hrest]
  omega

private lemma unicyclic_n3_adj {G : SimpleGraph (Fin 3)} (hG : isUnicyclic G) :
    ∀ i j : Fin 3, G.Adj i j ↔ i ≠ j := by
  have hsub : (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun e => G.Adj e.1 e.2) ⊆
      (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun e => e.1 ≠ e.2) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact G.ne_of_adj he
  have hcard : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun e => e.1 ≠ e.2)).card = 6 := by decide
  have heq : (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun e => G.Adj e.1 e.2) =
      (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun e => e.1 ≠ e.2) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hG.2])
  intro i j
  have hmem : (i, j) ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun e => G.Adj e.1 e.2) ↔
      (i, j) ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun e => e.1 ≠ e.2) := by rw [heq]
  simpa using hmem

private lemma unicyclic_n3 {G : SimpleGraph (Fin 3)} (hG : isUnicyclic G) :
    hasShapeG G (triLeavesGraph 3) := by
  refine ⟨Equiv.refl _, fun i j => ?_⟩
  rw [unicyclic_n3_adj hG i j]
  fin_cases i <;> fin_cases j <;> simp [triLeavesGraph, undirectedRel]

private lemma indPoly_cycle4_eq_triLeaves4 :
    ∀ x : ℝ, indPoly (cycleGraph 4) Finset.univ x = indPoly (triLeavesGraph 4) Finset.univ x := by
  have hiso : hasShapeG (triPathGraph 4) (triLeavesGraph 4) := by
    refine ⟨Equiv.swap (0 : Fin 4) (2 : Fin 4), fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [triPathGraph, triLeavesGraph, undirectedRel, Equiv.swap_apply_def]
  intro x
  rw [← indPoly_triPath_eq_cycle (by omega : 3 ≤ 4) x, indPoly_congr_hasShapeG hiso x]

private lemma delete_leaf_unicyclic {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    (hG : isUnicyclic G) (v : Fin n) (hv : G.degree v = 1) :
    ∃ (G' : SimpleGraph (Fin (n - 1))) (e : Fin (n - 1) ≃ {x : Fin n // x ≠ v}),
      isUnicyclic G' ∧
      (∀ a b : Fin (n - 1), G'.Adj a b ↔ G.Adj (e a).1 (e b).1) ∧
      (∀ x : ℝ, indPoly G (Finset.univ.erase v) x = indPoly G' Finset.univ x) := by
  have hcard_sub : Fintype.card {x : Fin n // x ≠ v} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {x : Fin n // x = v} = 1 := Fintype.card_unique
    omega
  let e : Fin (n - 1) ≃ {x : Fin n // x ≠ v} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_sub])
  let G' : SimpleGraph (Fin (n - 1)) := {
    Adj := fun a b => G.Adj (e a).1 (e b).1
    symm := ⟨fun _ _ h => G.adj_symm h⟩
    loopless := ⟨fun a h => G.loopless.irrefl _ h⟩
  }
  -- Unique neighbor w of v
  have hnb_v_pos : (G.neighborFinset v).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hv]
  rcases Finset.card_eq_one.mp hnb_v_pos with ⟨w, hw_eq⟩
  have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp (by rw [hw_eq]; exact Finset.mem_singleton_self w)
  have hv_nb : ∀ x, G.Adj v x → x = w := by
    intro x hx
    have : x ∈ ({w} : Finset (Fin n)) := by rw [← hw_eq]; exact (SimpleGraph.mem_neighborFinset G v x).mpr hx
    exact Finset.mem_singleton.mp this
  -- G' is connected: any path in G between two vertices != v cannot pass through v
  have hG'_conn : G'.Connected := by
    have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨walk⟩ := hG.1 (e a).1 (e b).1
    let p := walk.toPath
    have hno_v : ∀ x ∈ p.1.support, x ≠ v := by
      intro x hx hxv
      rw [hxv] at hx
      have hne_start : v ≠ (e a).1 := (e a).2.symm
      have hne_end : v ≠ (e b).1 := (e b).2.symm
      -- In a path from (e a).1 to (e b).1, any interior vertex has two distinct neighbors in the path
      have hinter : ∀ {s t : Fin n} (q : G.Walk s t), q.IsPath → v ∈ q.support → v ≠ s → v ≠ t → False := by
        intro s t q hq hmem hvs hvt
        induction q with
        | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem; exact hvs hmem
        | @cons s1 s2 t1 h12 q' ih =>
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
          rcases hmem with rfl | hmem'
          · exact hvs rfl
          · by_cases hvs2 : v = s2
            · subst hvs2
              cases q' with
              | nil => exact hvt rfl
              | @cons _ s3 _ h23 q'' =>
                have hs1_eq : s1 = w := hv_nb s1 (G.adj_symm h12)
                have hs3_eq : s3 = w := hv_nb s3 h23
                have hnodup := hq.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
                exact hnodup.1 (Or.inr (by rw [hs1_eq, ← hs3_eq]; exact SimpleGraph.Walk.start_mem_support q''))
            · exact ih hq.of_cons hmem' hvs2 hvt
      exact hinter p.1 p.2 hx hne_start hne_end
    have hlift : ∀ {s t : Fin n} (q : G.Walk s t), (∀ x ∈ q.support, x ≠ v) →
        ∀ (hs : s ≠ v) (ht : t ≠ v), G'.Reachable (e.symm ⟨s, hs⟩) (e.symm ⟨t, ht⟩) := by
      intro s t q hq hs ht
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons s1 s2 t1 h12 q' ih =>
        have hs2 : s2 ≠ v := hq s2 (by simp [SimpleGraph.Walk.support_cons])
        have hadj : G'.Adj (e.symm ⟨s1, hs⟩) (e.symm ⟨s2, hs2⟩) := by
          change G.Adj (e (e.symm ⟨s1, hs⟩)).1 (e (e.symm ⟨s2, hs2⟩)).1
          simp only [Equiv.apply_symm_apply]; exact h12
        exact (SimpleGraph.Adj.reachable hadj).trans
          (ih (fun x hx => hq x (List.mem_cons_of_mem _ hx)) hs2 ht)
    have hr := hlift p.1 hno_v (e a).2 (e b).2
    have hsub_eq : ∀ z : Fin (n - 1), (⟨(e z).1, (e z).2⟩ : {x : Fin n // x ≠ v}) = e z :=
      fun z => Subtype.eta _ _
    rw [hsub_eq a, hsub_eq b, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hr
    exact hr
  -- dirEdgeCard G' = 2 * (n - 1)
  have hG'_edges : dirEdgeCard G' = 2 * (n - 1) := by
    have hpart : (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => G.Adj p.1 p.2) =
        {(v, w), (w, v)} ∪ ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => G.Adj p.1 p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro hxy
        by_cases hxv : x = v
        · subst hxv; exact Or.inl (Or.inl ⟨rfl, hv_nb y hxy⟩)
        · by_cases hyv : y = v
          · subst hyv; exact Or.inl (Or.inr ⟨hv_nb x (G.adj_symm hxy), rfl⟩)
          · exact Or.inr ⟨hxy, hxv, hyv⟩
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hxy, _, _⟩)
        · exact hvw
        · exact G.adj_symm hvw
        · exact hxy
    have hdisj : Disjoint ({(v, w), (w, v)} : Finset (Fin n × Fin n))
        ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => G.Adj p.1 p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp2
      rcases hp1 with rfl | rfl
      · exact hp2.2.1 rfl
      · exact hp2.2.2 rfl
    have hpair_card : ({(v, w), (w, v)} : Finset (Fin n × Fin n)).card = 2 := by
      apply Finset.card_pair
      intro h; exact G.ne_of_adj hvw (congrArg Prod.fst h)
    have hbij : dirEdgeCard G' =
        ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => G.Adj p.1 p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v)).card := by
      apply Finset.card_bij (fun p _ => ((e p.1).1, (e p.2).1))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp, (e p.1).2, (e p.2).2⟩
      · intro p1 _ p2 _ h
        simp only [Prod.mk.injEq] at h
        have h1 : p1.1 = p2.1 := e.injective (Subtype.ext h.1)
        have h2 : p1.2 = p2.2 := e.injective (Subtype.ext h.2)
        exact Prod.ext h1 h2
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(e.symm ⟨p.1, hp.2.1⟩, e.symm ⟨p.2, hp.2.2⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change G.Adj (e (e.symm ⟨p.1, hp.2.1⟩)).1 (e (e.symm ⟨p.2, hp.2.2⟩)).1
          simp only [Equiv.apply_symm_apply]; exact hp.1
        · simp only [Equiv.apply_symm_apply]
    have hG_edges : dirEdgeCard G = 2 * n := hG.2
    have hcard_eq : dirEdgeCard G = 2 + dirEdgeCard G' := by
      change ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => G.Adj p.1 p.2)).card = _
      rw [hpart, Finset.card_union_of_disjoint hdisj, hpair_card, hbij]
    omega
  refine ⟨G', e, ⟨hG'_conn, hG'_edges⟩, fun _ _ => Iff.rfl, fun x => ?_⟩
  exact (indPoly_congr_bij G' G Finset.univ (Finset.univ.erase v) (fun a => (e a).1)
    (fun a _ => Finset.mem_erase.mpr ⟨(e a).2, Finset.mem_univ _⟩)
    (fun a _ b _ hab => e.injective (Subtype.ext hab))
    (fun y hy => ⟨e.symm ⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, by simp⟩)
    (fun _ _ _ _ => Iff.rfl) x).symm

private lemma unicyclic_n4_cases {G : SimpleGraph (Fin 4)} (hG : isUnicyclic G) :
    hasShapeG G (triLeavesGraph 4) ∨ hasShapeG G (cycleGraph 4) := by
  by_cases hleaf : leafCount G = 0
  · right
    have hno_leaf : ∀ v : Fin 4, G.degree v ≠ 1 := by
      intro v hv
      have hpos : 0 < leafCount G := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
      omega
    exact connected_two_regular_iso_cycle (by omega) hG.1 (two_regular_of_no_leaf (by omega) hG hno_leaf)
  · left
    obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hleaf)
    have hv : G.degree v = 1 := (Finset.mem_filter.mp hv_mem).2
    rcases delete_leaf_unicyclic (by omega) G hG v hv with ⟨G', e, hG'_uni, hG'_adj, _⟩
    have hG'_K3 := unicyclic_n3_adj hG'_uni
    -- Unique neighbor w of v
    have hnb_v_pos : (G.neighborFinset v).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hv]
    rcases Finset.card_eq_one.mp hnb_v_pos with ⟨w, hw_eq⟩
    have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp (by rw [hw_eq]; exact Finset.mem_singleton_self w)
    have hv_nb : ∀ x, G.Adj v x → x = w := by
      intro x hx
      have : x ∈ ({w} : Finset (Fin 4)) := by rw [← hw_eq]; exact (SimpleGraph.mem_neighborFinset G v x).mpr hx
      exact Finset.mem_singleton.mp this
    have hw_ne_v : w ≠ v := (G.ne_of_adj hvw).symm
    let w' : Fin 3 := e.symm ⟨w, hw_ne_v⟩
    -- Pick the other two elements of Fin 3 besides w'
    have hrem_card : ((Finset.univ : Finset (Fin 3)).erase w').card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rcases Finset.card_eq_two.mp hrem_card with ⟨a', b', hab'_ne, hrem_eq⟩
    have ha'_ne : a' ≠ w' := (Finset.mem_erase.mp (by rw [hrem_eq]; exact Finset.mem_insert_self _ _)).1
    have hb'_ne : b' ≠ w' := (Finset.mem_erase.mp (by rw [hrem_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
    let u1 : Fin 4 := (e a').1
    let u2 : Fin 4 := (e b').1
    have hu1_ne_v : u1 ≠ v := (e a').2
    have hu2_ne_v : u2 ≠ v := (e b').2
    have hu1_ne_w : u1 ≠ w := fun h => ha'_ne (e.injective (Subtype.ext (by simp [u1, w', h])))
    have hu2_ne_w : u2 ≠ w := fun h => hb'_ne (e.injective (Subtype.ext (by simp [u2, w', h])))
    have hu1_ne_u2 : u1 ≠ u2 := fun h => hab'_ne (e.injective (Subtype.ext h))
    have hadj_tri : ∀ x y : Fin 4, x ≠ v → y ≠ v → (G.Adj x y ↔ x ≠ y) := by
      intro x y hxv hyv
      have h1 := hG'_adj (e.symm ⟨x, hxv⟩) (e.symm ⟨y, hyv⟩)
      rw [hG'_K3] at h1
      simp only [Equiv.apply_symm_apply] at h1
      rw [← h1]
      exact ⟨fun h hxy => h (congrArg e.symm (Subtype.ext hxy)),
             fun h hxy => h (by have := congrArg (fun t => (e t).1) hxy; simpa using this)⟩
    -- Define f : Fin 4 -> Fin 4 mapping 0 |-> w, 1 |-> u1, 2 |-> u2, 3 |-> v
    let f : Fin 4 → Fin 4 := fun i =>
      if i = 0 then w else if i = 1 then u1 else if i = 2 then u2 else v
    have hf_inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      all_goals first
        | exact absurd hij hu1_ne_w.symm
        | exact absurd hij hu2_ne_w.symm
        | exact absurd hij hw_ne_v
        | exact absurd hij hu1_ne_w
        | exact absurd hij hu1_ne_u2
        | exact absurd hij hu1_ne_v
        | exact absurd hij hu2_ne_w
        | exact absurd hij hu1_ne_u2.symm
        | exact absurd hij hu2_ne_v
        | exact absurd hij hw_ne_v.symm
        | exact absurd hij hu1_ne_v.symm
        | exact absurd hij hu2_ne_v.symm
    let eInv : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have heInv : ∀ i j : Fin 4, G.Adj (eInv i) (eInv j) ↔ (triLeavesGraph 4).Adj i j := by
      intro i j
      change G.Adj (f i) (f j) ↔ (triLeavesGraph 4).Adj i j
      fin_cases i <;> fin_cases j <;> simp [f, triLeavesGraph, undirectedRel]
      all_goals first
        | exact (hadj_tri _ _ hw_ne_v hu1_ne_v).mpr hu1_ne_w.symm
        | exact (hadj_tri _ _ hw_ne_v hu2_ne_v).mpr hu2_ne_w.symm
        | exact G.adj_symm hvw
        | exact (hadj_tri _ _ hu1_ne_v hw_ne_v).mpr hu1_ne_w
        | exact (hadj_tri _ _ hu1_ne_v hu2_ne_v).mpr hu1_ne_u2
        | exact fun h => hu1_ne_w (hv_nb u1 (G.adj_symm h))
        | exact (hadj_tri _ _ hu2_ne_v hw_ne_v).mpr hu2_ne_w
        | exact (hadj_tri _ _ hu2_ne_v hu1_ne_v).mpr hu1_ne_u2.symm
        | exact fun h => hu2_ne_w (hv_nb u2 (G.adj_symm h))
        | exact hvw
        | exact fun h => hu1_ne_w (hv_nb u1 h)
        | exact fun h => hu2_ne_w (hv_nb u2 h)
    refine ⟨eInv.symm, fun i j => ?_⟩
    have h := heInv (eInv.symm i) (eInv.symm j)
    simpa using h

-- Upper bound G ⪯ U_n for all n >= 3 by induction on n
private lemma unicyclic_le_triLeaves :
    ∀ n : ℕ, 3 ≤ n → ∀ G : SimpleGraph (Fin n), isUnicyclic G →
      indLe (indPoly G Finset.univ) (indPoly (triLeavesGraph n) Finset.univ) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hn G hG
    by_cases hm2 : m = 2
    · subst hm2
      have hiso := unicyclic_n3 hG
      have hpoly : indPoly G Finset.univ = indPoly (triLeavesGraph 3) Finset.univ :=
        funext (indPoly_congr_hasShapeG hiso)
      rw [hpoly]
      exact indLe_refl_graph (triLeavesGraph 3) Finset.univ ⟨0, Finset.mem_univ _⟩
    · by_cases hm3 : m = 3
      · subst hm3
        rcases unicyclic_n4_cases hG with hiso | hiso
        · have hpoly : indPoly G Finset.univ = indPoly (triLeavesGraph 4) Finset.univ :=
            funext (indPoly_congr_hasShapeG hiso)
          rw [hpoly]
          exact indLe_refl_graph (triLeavesGraph 4) Finset.univ ⟨0, Finset.mem_univ _⟩
        · have hpoly : indPoly G Finset.univ = indPoly (triLeavesGraph 4) Finset.univ := by
            funext x; rw [indPoly_congr_hasShapeG hiso x, indPoly_cycle4_eq_triLeaves4 x]
          rw [hpoly]
          exact indLe_refl_graph (triLeavesGraph 4) Finset.univ ⟨0, Finset.mem_univ _⟩
      · have hm4 : 4 ≤ m := by omega
        by_cases hleaf : leafCount G = 0
        · have hno_leaf : ∀ v : Fin (m + 1), G.degree v ≠ 1 := by
            intro v hv
            have hpos : 0 < leafCount G := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
            omega
          have hiso : hasShapeG G (cycleGraph (m + 1)) :=
            connected_two_regular_iso_cycle (by omega) hG.1 (two_regular_of_no_leaf (by omega) hG hno_leaf)
          have hpoly : indPoly G Finset.univ = indPoly (cycleGraph (m + 1)) Finset.univ :=
            funext (indPoly_congr_hasShapeG hiso)
          rw [hpoly]
          exact (cycle_le_unicyclic_and_eq (by omega) (leafCount (triLeavesGraph (m + 1)))
            (triLeavesGraph (m + 1)) (triLeavesGraph_isUnicyclic (by omega)) rfl).1
        · obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hleaf)
          have hv : G.degree v = 1 := (Finset.mem_filter.mp hv_mem).2
          let u : Fin (m + 1) := ⟨m, by omega⟩
          apply indLe_of_vertex_rec G Finset.univ v (Finset.mem_univ v)
            (triLeavesGraph (m + 1)) Finset.univ u (Finset.mem_univ u)
          · -- h1: G - v ⪯ U_{m+1} - u
            rcases delete_leaf_unicyclic (by omega) G hG v hv with ⟨G', _, hG'_uni, _, hG'_poly⟩
            have hih := ih (by omega) G' hG'_uni
            have hU_poly : ∀ x : ℝ, indPoly (triLeavesGraph (m + 1)) (Finset.univ.erase u) x =
                indPoly (triLeavesGraph m) Finset.univ x := by
              intro x
              exact (indPoly_congr_bij (triLeavesGraph m) (triLeavesGraph (m + 1))
                Finset.univ (Finset.univ.erase u) Fin.castSucc
                (fun a _ => Finset.mem_erase.mpr ⟨by
                  intro h; have := congrArg Fin.val h; dsimp [u] at this; omega, Finset.mem_univ _⟩)
                (fun a _ b _ h => Fin.castSucc_injective m h)
                (fun y hy => by
                  have hne : y ≠ u := (Finset.mem_erase.mp hy).1
                  have hlt : y.val < m := by
                    have := y.isLt
                    have : y.val ≠ m := fun h => hne (Fin.ext h)
                    omega
                  exact ⟨⟨y.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                (fun a _ b _ => by simp only [triLeavesGraph, undirectedRel, Fin.val_castSucc]) x).symm
            have hfun1 : indPoly G (Finset.univ.erase v) = indPoly G' Finset.univ := funext hG'_poly
            have hfun2 : indPoly (triLeavesGraph (m + 1)) (Finset.univ.erase u) =
                indPoly (triLeavesGraph m) Finset.univ := funext hU_poly
            rw [hfun1, hfun2]
            exact hih
          · -- h2: U_{m+1} - N[u] ⪯ G - N[v]
            set U1 := Finset.univ \ closedNbhd (triLeavesGraph (m + 1)) Finset.univ u
            set U2 := Finset.univ \ closedNbhd G Finset.univ v
            -- Unique neighbor w of v in G
            have hnb_v_pos : (G.neighborFinset v).card = 1 := by
              rw [SimpleGraph.card_neighborFinset_eq_degree, hv]
            rcases Finset.card_eq_one.mp hnb_v_pos with ⟨w, hw_eq⟩
            have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp (by rw [hw_eq]; exact Finset.mem_singleton_self w)
            have hv_nb : ∀ x, G.Adj v x → x = w := by
              intro x hx
              have : x ∈ ({w} : Finset (Fin (m + 1))) := by rw [← hw_eq]; exact (SimpleGraph.mem_neighborFinset G v x).mpr hx
              exact Finset.mem_singleton.mp this
            have hvw_ne : v ≠ w := G.ne_of_adj hvw
            have hU2_eq : U2 = (Finset.univ.erase v).erase w := by
              ext x
              simp only [U2, Finset.mem_sdiff, Finset.mem_univ, true_and, closedNbhd, Finset.mem_filter,
                Finset.mem_erase, and_true]
              constructor
              · intro hx; push Not at hx
                exact ⟨fun h => hx.2 (h ▸ hvw), hx.1⟩
              · rintro ⟨hxw, hxv⟩
                rintro (rfl | hadj)
                · exact hxv rfl
                · exact hxw (hv_nb x hadj)
            have hU2_card : U2.card = m - 1 := by
              rw [hU2_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw_ne.symm, Finset.mem_univ _⟩),
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              omega
            -- Find an edge (a, b) inside U2
            have hex_edge : ∃ a ∈ U2, ∃ b ∈ U2, G.Adj a b := by
              -- Directed edges with neither endpoint = w
              let E_all := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter (fun p => G.Adj p.1 p.2)
              let E_w1 := E_all.filter (fun p => p.1 = w)
              let E_w2 := E_all.filter (fun p => p.2 = w)
              let E_in := E_all.filter (fun p => p.1 ≠ w ∧ p.2 ≠ w)
              have hsub : E_all ⊆ E_w1 ∪ E_w2 ∪ E_in := by
                intro p hp
                simp only [Finset.mem_union, E_w1, E_w2, E_in, Finset.mem_filter]
                by_cases h1 : p.1 = w
                · exact Or.inl (Or.inl ⟨hp, h1⟩)
                · by_cases h2 : p.2 = w
                  · exact Or.inl (Or.inr ⟨hp, h2⟩)
                  · exact Or.inr ⟨hp, h1, h2⟩
              have hcard_w1 : E_w1.card ≤ G.degree w := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                apply Finset.card_le_card_of_injOn Prod.snd
                · intro p hp
                  rw [Finset.mem_coe] at hp ⊢
                  simp only [E_w1, E_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                  rw [SimpleGraph.mem_neighborFinset, ← hp.2]; exact hp.1
                · intro p1 hp1 p2 hp2 h
                  rw [Finset.mem_coe] at hp1 hp2
                  simp only [E_w1, Finset.mem_filter] at hp1 hp2
                  exact Prod.ext (hp1.2.trans hp2.2.symm) h
              have hcard_w2 : E_w2.card ≤ G.degree w := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                apply Finset.card_le_card_of_injOn Prod.fst
                · intro p hp
                  rw [Finset.mem_coe] at hp ⊢
                  simp only [E_w2, E_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                  rw [SimpleGraph.mem_neighborFinset, ← hp.2]; exact G.adj_symm hp.1
                · intro p1 hp1 p2 hp2 h
                  rw [Finset.mem_coe] at hp1 hp2
                  simp only [E_w2, Finset.mem_filter] at hp1 hp2
                  exact Prod.ext h (hp1.2.trans hp2.2.symm)
              have hdeg_le : G.degree w ≤ m := by
                have h := G.degree_lt_card_verts w
                rw [Fintype.card_fin] at h; omega
              have hle_sum : E_all.card ≤ E_w1.card + E_w2.card + E_in.card := by
                calc E_all.card ≤ (E_w1 ∪ E_w2 ∪ E_in).card := Finset.card_le_card hsub
                  _ ≤ (E_w1 ∪ E_w2).card + E_in.card := Finset.card_union_le _ _
                  _ ≤ E_w1.card + E_w2.card + E_in.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
              have hall : E_all.card = 2 * (m + 1) := hG.2
              have hpos : 0 < E_in.card := by omega
              obtain ⟨⟨a, b⟩, hab_mem⟩ := Finset.card_pos.mp hpos
              simp only [E_in, E_all, Finset.mem_filter, Finset.mem_univ, true_and] at hab_mem
              have hav : a ≠ v := fun h => hab_mem.2.2 (hv_nb b (h ▸ hab_mem.1))
              have hbv : b ≠ v := fun h => hab_mem.2.1 (hv_nb a (G.adj_symm (h ▸ hab_mem.1)))
              refine ⟨a, ?_, b, ?_, hab_mem.1⟩
              · rw [hU2_eq]; exact Finset.mem_erase.mpr ⟨hab_mem.2.1, Finset.mem_erase.mpr ⟨hav, Finset.mem_univ _⟩⟩
              · rw [hU2_eq]; exact Finset.mem_erase.mpr ⟨hab_mem.2.2, Finset.mem_erase.mpr ⟨hbv, Finset.mem_univ _⟩⟩
            rcases hex_edge with ⟨a, haU2, b, hbU2, hab⟩
            have hab_ne : a ≠ b := G.ne_of_adj hab
            -- Characterize U1: vertices 1..m-1, only edge is {1, 2}
            let v0 : Fin (m + 1) := ⟨0, by omega⟩
            let v1 : Fin (m + 1) := ⟨1, by omega⟩
            let v2 : Fin (m + 1) := ⟨2, by omega⟩
            have hU1_mem : ∀ x : Fin (m + 1), x ∈ U1 ↔ 1 ≤ x.val ∧ x.val < m := by
              intro x
              have hx_lt := x.isLt
              simp only [U1, Finset.mem_sdiff, Finset.mem_univ, true_and, closedNbhd, Finset.mem_filter,
                triLeavesGraph, undirectedRel, Fin.ext_iff]
              dsimp only [u]
              omega
            have hU1_eq : U1 = (Finset.univ.erase u).erase v0 := by
              ext x; rw [hU1_mem]
              have hx_lt := x.isLt
              simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
              dsimp only [u, v0]; omega
            have hU1_card : U1.card = m - 1 := by
              rw [hU1_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by
                intro h; have := congrArg Fin.val h; dsimp [u, v0] at this; omega, Finset.mem_univ _⟩),
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              omega
            have hv1U1 : v1 ∈ U1 := (hU1_mem v1).mpr (by dsimp [v1]; omega)
            have hv2U1 : v2 ∈ U1 := (hU1_mem v2).mpr (by dsimp [v2]; omega)
            have hv12_ne : v1 ≠ v2 := by intro h; have := congrArg Fin.val h; dsimp [v1, v2] at this; omega
            -- Bijection between U1  {v1, v2} and U2  {a, b}
            let R1 := (U1.erase v1).erase v2
            let R2 := (U2.erase a).erase b
            have hR_card : R1.card = R2.card := by
              have h1 : R1.card = m - 3 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv12_ne.symm, hv2U1⟩),
                  Finset.card_erase_of_mem hv1U1, hU1_card]
                omega
              have h2 : R2.card = m - 3 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab_ne.symm, hbU2⟩),
                  Finset.card_erase_of_mem haU2, hU2_card]
                omega
              rw [h1, h2]
            let gR : {x : Fin (m + 1) // x ∈ R1} ≃ {x : Fin (m + 1) // x ∈ R2} :=
              Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hR_card])
            let f : Fin (m + 1) → Fin (m + 1) := fun x =>
              if x = v1 then a
              else if x = v2 then b
              else if hx : x ∈ R1 then (gR ⟨x, hx⟩).1
              else x
            have hf_mem : ∀ x ∈ U1, f x ∈ U2 := by
              intro x hx
              dsimp only [f]
              split_ifs with h1 h2 h3
              · exact haU2
              · exact hbU2
              · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (gR ⟨x, h3⟩).2)
              · exfalso; exact h3 (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩)
            have hf_v1 : f v1 = a := by simp [f]
            have hf_v2 : f v2 = b := by simp [f, hv12_ne.symm]
            have hf_R1 : ∀ x (hx : x ∈ R1), f x = (gR ⟨x, hx⟩).1 := by
              intro x hx
              have hx2 : x ≠ v2 := (Finset.mem_erase.mp hx).1
              have hx1 : x ≠ v1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
              simp only [f, hx1, hx2, hx, ↓reduceDIte, ↓reduceIte]
            have hU1_cases : ∀ x ∈ U1, x = v1 ∨ x = v2 ∨ x ∈ R1 := by
              intro x hx
              by_cases h1 : x = v1; · exact Or.inl h1
              by_cases h2 : x = v2; · exact Or.inr (Or.inl h2)
              exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩))
            have hf_inj : Set.InjOn f U1 := by
              intro x hx y hy hxy
              rw [Finset.mem_coe] at hx hy
              rcases hU1_cases x hx with rfl | rfl | hxR <;>
              rcases hU1_cases y hy with rfl | rfl | hyR
              · rfl
              · rw [hf_v1, hf_v2] at hxy; exact absurd hxy hab_ne
              · rw [hf_v1, hf_R1 y hyR] at hxy
                have hm := (gR ⟨y, hyR⟩).2; rw [← hxy] at hm
                exact absurd rfl (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1
              · rw [hf_v2, hf_v1] at hxy; exact absurd hxy.symm hab_ne
              · rfl
              · rw [hf_v2, hf_R1 y hyR] at hxy
                have hm := (gR ⟨y, hyR⟩).2; rw [← hxy] at hm
                exact absurd rfl (Finset.mem_erase.mp hm).1
              · rw [hf_R1 x hxR, hf_v1] at hxy
                have hm := (gR ⟨x, hxR⟩).2; rw [hxy] at hm
                exact absurd rfl (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1
              · rw [hf_R1 x hxR, hf_v2] at hxy
                have hm := (gR ⟨x, hxR⟩).2; rw [hxy] at hm
                exact absurd rfl (Finset.mem_erase.mp hm).1
              · rw [hf_R1 x hxR, hf_R1 y hyR] at hxy
                exact congrArg Subtype.val (gR.injective (Subtype.ext hxy))
            have hf_adj : ∀ x ∈ U1, ∀ y ∈ U1, (triLeavesGraph (m + 1)).Adj x y → G.Adj (f x) (f y) := by
              intro x hx y hy hxy
              rw [hU1_mem] at hx hy
              have hcases : (x = v1 ∧ y = v2) ∨ (x = v2 ∧ y = v1) := by
                simp only [triLeavesGraph, undirectedRel] at hxy
                rcases hxy with (⟨h0, _⟩ | ⟨h1, h2⟩) | (⟨h0, _⟩ | ⟨h1, h2⟩)
                · omega
                · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
                · omega
                · exact Or.inr ⟨Fin.ext h2, Fin.ext h1⟩
              rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp only [f, ↓reduceIte, hv12_ne.symm]; exact hab
              · simp only [f, ↓reduceIte, hv12_ne.symm]; exact G.adj_symm hab
            exact (indLe_of_embedding (triLeavesGraph (m + 1)) U1 G U2 ⟨a, haU2⟩ f hf_mem hf_inj hf_adj).1

-- ============================================================================
-- Section 5: Final bridge to wishpool_target_prop
-- ============================================================================

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n hn
  dsimp only
  intro G hG
  have hcycle_adj : ∀ i j : Fin n, (cycleGraph n).Adj i j ↔
      (i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 0)) ∨
      (j.val + 1 = i.val ∨ (j.val + 1 = n ∧ i.val = 0)) := by
    intro i j
    simp only [cycleGraph, undirectedRel, ne_eq, Fin.ext_iff]
    omega
  have heval_iff : ∀ (adj : Fin n → Fin n → Prop) (H : SimpleGraph (Fin n)),
      (∀ i j, adj i j ↔ H.Adj i j) → ∀ x : ℝ,
      Finset.sum (Finset.univ : Finset (Fin n)).powerset (fun S =>
        letI : Decidable (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ adj a b) := Classical.propDecidable _
        if (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ adj a b) then x ^ S.card else 0) =
      indPoly H Finset.univ x := by
    intro adj H hadj x
    dsimp only [indPoly]
    apply Finset.sum_congr rfl
    intro S _
    have hiff : (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ adj a b) ↔ indSet H S := by
      constructor <;> intro h a ha b hb hne <;> [rw [← hadj]; rw [hadj]] <;> exact h a ha b hb hne
    by_cases h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ adj a b
    · have h' : indSet H S := hiff.mp h
      rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
    · have h' : ¬ indSet H S := fun hx => h (hiff.mpr hx)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]
  have heval_G := heval_iff G.Adj G (fun _ _ => Iff.rfl)
  have heval_C := heval_iff
    (fun i j => (i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 0)) ∨
      (j.val + 1 = i.val ∨ (j.val + 1 = n ∧ i.val = 0)))
    (cycleGraph n) (fun i j => (hcycle_adj i j).symm)
  have heval_U := heval_iff
    (fun i j => (i.val = 0 ∧ 0 < j.val ∨ i.val = 1 ∧ j.val = 2) ∨
      (j.val = 0 ∧ 0 < i.val ∨ j.val = 1 ∧ i.val = 2))
    (triLeavesGraph n) (fun _ _ => Iff.rfl)
  have hG_uni : isUnicyclic G := hG
  have hC := cycle_le_unicyclic_and_eq hn (leafCount G) G hG_uni rfl
  have hU := unicyclic_le_triLeaves n hn G hG_uni
  have hshape_cycle : (∃ e : Fin n ≃ Fin n, ∀ i j : Fin n, G.Adj i j ↔
      ((e i).val + 1 = (e j).val ∨ ((e i).val + 1 = n ∧ (e j).val = 0)) ∨
      ((e j).val + 1 = (e i).val ∨ ((e j).val + 1 = n ∧ (e i).val = 0))) ↔
      hasShapeG G (cycleGraph n) := by
    constructor <;> rintro ⟨e, he⟩ <;> refine ⟨e, fun i j => ?_⟩
    · rw [hcycle_adj]; exact he i j
    · rw [← hcycle_adj]; exact he i j
  have hfc : (fun x : ℝ => Finset.sum (Finset.univ : Finset (Fin n)).powerset (fun S =>
      letI : Decidable (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (((a.val + 1 = b.val ∨ a.val + 1 = n ∧ b.val = 0) ∨
        (b.val + 1 = a.val ∨ b.val + 1 = n ∧ a.val = 0)))) := Classical.propDecidable _
      if (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (((a.val + 1 = b.val ∨ a.val + 1 = n ∧ b.val = 0) ∨
        (b.val + 1 = a.val ∨ b.val + 1 = n ∧ a.val = 0)))) then x ^ S.card else 0)) =
      indPoly (cycleGraph n) Finset.univ := funext heval_C
  have hfG : (fun x : ℝ => Finset.sum (Finset.univ : Finset (Fin n)).powerset (fun S =>
      letI : Decidable (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ G.Adj a b) := Classical.propDecidable _
      if (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ G.Adj a b) then x ^ S.card else 0)) =
      indPoly G Finset.univ := funext heval_G
  have hfU : (fun x : ℝ => Finset.sum (Finset.univ : Finset (Fin n)).powerset (fun S =>
      letI : Decidable (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (((a.val = 0 ∧ 0 < b.val ∨ a.val = 1 ∧ b.val = 2) ∨
        (b.val = 0 ∧ 0 < a.val ∨ b.val = 1 ∧ a.val = 2)))) := Classical.propDecidable _
      if (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (((a.val = 0 ∧ 0 < b.val ∨ a.val = 1 ∧ b.val = 2) ∨
        (b.val = 0 ∧ 0 < a.val ∨ b.val = 1 ∧ a.val = 2)))) then x ^ S.card else 0)) =
      indPoly (triLeavesGraph n) Finset.univ := funext heval_U
  refine ⟨?_, ?_, ?_, ?_⟩
  · change indLe _ _
    rw [hfc, hfG]
    exact hC.1
  · change indLe _ _
    rw [hfG, hfU]
    exact hU
  · rw [hshape_cycle]
    constructor
    · intro h
      exact hC.2 (fun x => by have := h x; rw [← heval_G x, ← heval_C x]; exact this)
    · rintro (h | h) x
      · rw [heval_G x, heval_C x]; exact indPoly_congr_hasShapeG h x
      · rw [heval_G x, heval_C x]
        have h' : hasShapeG G (triPathGraph n) := h
        rw [indPoly_congr_hasShapeG h' x, indPoly_triPath_eq_cycle hn x]
  · rw [hshape_cycle]
    constructor
    · intro h
      have hsame : ∀ x : ℝ, indPoly G Finset.univ x = indPoly (triLeavesGraph n) Finset.univ x := by
        intro x; have := h x; rw [← heval_G x, ← heval_U x]; exact this
      by_cases hn3 : n = 3
      · subst hn3; exact Or.inl (unicyclic_n3 hG_uni)
      · by_cases hn4 : n = 4
        · subst hn4
          rcases unicyclic_n4_cases hG_uni with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨rfl, h2⟩
        · exact Or.inl (lemma_2_6_ge5 (by omega) hG_uni hsame)
    · rintro (h | ⟨rfl, h⟩) x
      · rw [heval_G x, heval_U x]
        have h' : hasShapeG G (triLeavesGraph n) := h
        exact indPoly_congr_hasShapeG h' x
      · rw [heval_G x, heval_U x, indPoly_congr_hasShapeG h x, indPoly_cycle4_eq_triLeaves4 x]
