import Target

open Classical

theorem bubble_coefficient_integral (L n : ℕ) (hn : 1 ≤ n) (hle : n ≤ L / 5) :
    ∃ A : ℕ,
      (A : ℚ) = ((L : ℚ) / (n : ℚ)) * (Nat.choose (L - 4 * n - 1) (n - 1) : ℚ) ∧
      (A : ℚ) =
        ((L : ℚ) / ((L : ℚ) - 4 * (n : ℚ))) * (Nat.choose (L - 4 * n) n : ℚ) := by
  have hspace : 5 * n ≤ L := by omega
  let M := L - 4 * n
  have hm : 1 ≤ M := by omega
  have hL : L = M + 4 * n := by omega
  have hmQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hm
  have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hLQ : (L : ℚ) = (M : ℚ) + 4 * (n : ℚ) := by exact_mod_cast hL
  have hbinom := Nat.add_one_mul_choose_eq (M - 1) (n - 1)
  rw [show M - 1 + 1 = M by omega, show n - 1 + 1 = n by omega] at hbinom
  have hbinomQ : (M : ℚ) * ((M - 1).choose (n - 1) : ℚ) =
      (M.choose n : ℚ) * (n : ℚ) := by exact_mod_cast hbinom
  change ∃ A : ℕ, (A : ℚ) = (L : ℚ) / (n : ℚ) * ((M - 1).choose (n - 1) : ℚ) ∧
    (A : ℚ) = (L : ℚ) / ((L : ℚ) - 4 * (n : ℚ)) * (M.choose n : ℚ)
  refine ⟨M.choose n + 4 * (M - 1).choose (n - 1), ?_, ?_⟩
  · push_cast
    field_simp
    rw [hLQ]
    linear_combination -hbinomQ
  · have hd : (L : ℚ) - 4 * (n : ℚ) = (M : ℚ) := by linarith
    rw [hd]
    push_cast
    field_simp
    rw [hLQ]
    linear_combination 4 * hbinomQ

theorem bubble_labellings {L : ℕ} (B : Finset (Fin L)) (E : ℤ) :
    (B.powerset.filter (fun S => 2 * (S.card : ℤ) - (B.card : ℤ) = E)).card =
      bubbleB B.card E := by
  classical
  unfold bubbleB
  split_ifs with h
  · obtain ⟨habs, m, hm⟩ := h
    have hnonneg : 0 ≤ m := by
      have hlo := (abs_le.mp habs).1
      omega
    have hfilter :
        B.powerset.filter (fun S => 2 * (S.card : ℤ) - (B.card : ℤ) = E) =
          B.powersetCard m.toNat := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      exact and_congr_right fun _ => by omega
    rw [hfilter, Finset.card_powersetCard, show ((B.card : ℤ) + E) / 2 = m by omega]
  · have hEmpty :
        B.powerset.filter (fun S => 2 * (S.card : ℤ) - (B.card : ℤ) = E) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨hsub, hE⟩ := Finset.mem_filter.mp hS
      have hsize := Finset.card_le_card (Finset.mem_powerset.mp hsub)
      apply h
      constructor
      · apply abs_le.mpr
        omega
      · exact ⟨(S.card : ℤ), by omega⟩
    simp [hEmpty]

noncomputable def bubblePlacements (L n : ℕ) : Finset (Finset (Fin L)) :=
  (Finset.univ : Finset (Finset (Fin L))).filter
    (fun B => bubbleAdmissible L B ∧ B.card = n)

theorem bubble_grouped_by_size (L : ℕ) (E : ℤ) :
    bubbleD L E =
      ∑ n ∈ Finset.range (L + 1), (bubblePlacements L n).card * bubbleB n E := by
  classical
  let placements : Finset (Finset (Fin L)) := Finset.univ.filter (bubbleAdmissible L)
  have hfiber (n : ℕ) : placements.filter (fun B => B.card = n) = bubblePlacements L n := by
    simp [placements, bubblePlacements, Finset.filter_filter]
  have hcard (B : Finset (Fin L)) : B.card ∈ Finset.range (L + 1) := by
    have hle : B.card ≤ L := by simpa using B.card_le_univ
    exact Finset.mem_range.mpr (by omega)
  unfold bubbleD
  change ∑ B ∈ placements, _ = _
  calc
    _ = ∑ B ∈ placements, bubbleB B.card E := by
      exact Finset.sum_congr rfl fun B _ => bubble_labellings B E
    _ = ∑ n ∈ Finset.range (L + 1), ∑ B ∈ placements.filter (fun B => B.card = n),
          bubbleB B.card E := (Finset.sum_fiberwise_of_maps_to (fun B _ => hcard B) _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      rw [← hfiber]
      apply Finset.sum_const_nat
      intro B hB
      rw [(Finset.mem_filter.mp hB).2]

theorem bubble_packing_bound {L : ℕ} (hL : 5 ≤ L) (B : Finset (Fin L))
    (hB : bubbleAdmissible L B) : B.card ≤ L / 5 := by
  classical
  have hLp : 0 < L := by omega
  let placed : B × Fin 5 → Fin L :=
    fun ai => ⟨(ai.1.val.val + ai.2.val) % L, Nat.mod_lt _ hLp⟩
  have once (m : ℕ) (hm : m < L + L) :
      m % L = if L ≤ m then m - L else m := by
    split_ifs with h
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have off (a : Fin L) (i : Fin 5) :
      (a.val + i.val) % L =
        if L ≤ a.val + i.val then a.val + i.val - L else a.val + i.val :=
    once _ (by have := a.isLt; have := i.isLt; omega)
  have dist (a b : Fin L) :
      bubbleCwDist a b = if a.val ≤ b.val then b.val - a.val else b.val + L - a.val := by
    have ha := a.isLt
    have hb := b.isLt
    unfold bubbleCwDist
    rw [once _ (by omega)]
    split_ifs <;> omega
  have hinj : Function.Injective placed := by
    rintro ⟨⟨a, ha⟩, i⟩ ⟨⟨b, hb⟩, j⟩ h
    have hval := congrArg Fin.val h
    change (a.val + i.val) % L = (b.val + j.val) % L at hval
    rw [off a i, off b j] at hval
    have hai := a.isLt
    have hbi := b.isLt
    have hii := i.isLt
    have hji := j.isLt
    by_cases hab : a = b
    · subst b
      have hij : i = j := by
        apply Fin.ext
        split_ifs at hval <;> omega
      subst j
      rfl
    · exfalso
      have ha5 := hB a ha b hb hab
      have hb5 := hB b hb a ha (Ne.symm hab)
      rw [dist] at ha5 hb5
      split_ifs at hval ha5 hb5 <;> omega
  have hle := Fintype.card_le_of_injective placed hinj
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hle
  omega

theorem bubble_cwDist_eq_sub {L : ℕ} (a b : Fin L) :
    bubbleCwDist a b = (b - a).val := by
  rw [bubbleCwDist, Fin.val_sub]
  congr 1
  have := a.isLt
  omega

theorem bubble_rotate_admissible {L : ℕ} [NeZero L]
    (a : Fin L) (B : Finset (Fin L)) :
    bubbleAdmissible L (B.map (Equiv.subRight a).toEmbedding) ↔ bubbleAdmissible L B := by
  constructor
  · intro h x hx y hy hxy
    have hx' := (Finset.mem_map (f := (Equiv.subRight a).toEmbedding)).mpr ⟨x, hx, rfl⟩
    have hy' := (Finset.mem_map (f := (Equiv.subRight a).toEmbedding)).mpr ⟨y, hy, rfl⟩
    have hd := h (x - a) hx' (y - a) hy' (fun hEq => hxy ((Equiv.subRight a).injective hEq))
    simpa only [bubble_cwDist_eq_sub, sub_sub_sub_cancel_right] using hd
  · intro h x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    have hd := h u hu v hv (fun hEq => hxy (congrArg (Equiv.subRight a) hEq))
    simpa only [Equiv.toEmbedding_apply, Equiv.subRight_apply, bubble_cwDist_eq_sub,
      sub_sub_sub_cancel_right] using hd

noncomputable def bubbleMarkedAt {L : ℕ} (n : ℕ) (a : Fin L) :
    Finset (Finset (Fin L)) :=
  (bubblePlacements L n).filter (a ∈ ·)

theorem bubble_mem_markedAt {L n : ℕ} (a : Fin L) (B : Finset (Fin L)) :
    B ∈ bubbleMarkedAt n a ↔ (bubbleAdmissible L B ∧ B.card = n) ∧ a ∈ B := by
  simp [bubbleMarkedAt, bubblePlacements]

noncomputable def bubbleRotateMarked {L : ℕ} [NeZero L] (n : ℕ) (a : Fin L) :
    ↥(bubbleMarkedAt n a) ≃ ↥(bubbleMarkedAt n (0 : Fin L)) := by
  let e := Equiv.subRight a
  have undo (B : Finset (Fin L)) : (B.map e.toEmbedding).map e.symm.toEmbedding = B := by
    ext x
    simp
  have redo (B : Finset (Fin L)) : (B.map e.symm.toEmbedding).map e.toEmbedding = B := by
    ext x
    simp
  refine ⟨fun B => ⟨B.val.map e.toEmbedding, ?_⟩, fun B => ⟨B.val.map e.symm.toEmbedding, ?_⟩,
    fun B => Subtype.ext (undo B.val), fun B => Subtype.ext (redo B.val)⟩
  · obtain ⟨⟨hadm, hc⟩, ha⟩ := (bubble_mem_markedAt a B.val).mp B.property
    apply (bubble_mem_markedAt 0 _).mpr
    exact ⟨⟨(bubble_rotate_admissible a B.val).mpr hadm, by simpa using hc⟩,
      Finset.mem_map.mpr ⟨a, ha, by simp [e]⟩⟩
  · obtain ⟨⟨hadm, hc⟩, h0⟩ := (bubble_mem_markedAt 0 B.val).mp B.property
    apply (bubble_mem_markedAt a _).mpr
    refine ⟨⟨(bubble_rotate_admissible a _).mp ?_, by simpa using hc⟩,
      Finset.mem_map.mpr ⟨0, h0, ?_⟩⟩
    · change bubbleAdmissible L ((B.val.map e.symm.toEmbedding).map e.toEmbedding)
      rw [redo]
      exact hadm
    · exact e.symm_apply_eq.mpr (by simp [e])

noncomputable def bubbleMarkingEquiv (L n : ℕ) :
    (Σ B : ↥(bubblePlacements L n), ↥(B.val)) ≃
      (Σ a : Fin L, ↥(bubbleMarkedAt n a)) where
  toFun p := ⟨p.2.val, p.1.val, Finset.mem_filter.mpr ⟨p.1.property, p.2.property⟩⟩
  invFun p := ⟨⟨p.2.val, (Finset.mem_filter.mp p.2.property).1⟩,
    p.1, (Finset.mem_filter.mp p.2.property).2⟩
  left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

theorem bubble_count_marked_centers (L n : ℕ) [NeZero L] :
    (bubblePlacements L n).card * n = L * (bubbleMarkedAt n (0 : Fin L)).card := by
  classical
  let e := (bubbleMarkingEquiv L n).trans
    ((Equiv.sigmaCongrRight (bubbleRotateMarked n)).trans
      (Equiv.sigmaEquivProd (Fin L) ↥(bubbleMarkedAt n (0 : Fin L))))
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
    Fintype.card_sigma] at hcard
  have hsum : (∑ B : ↥(bubblePlacements L n), B.val.card) =
      (bubblePlacements L n).card * n := by
    rw [Finset.sum_const_nat]
    · exact congrArg (· * n) (Fintype.card_coe _)
    · intro B _
      exact (Finset.mem_filter.mp B.property).2.2
  rwa [hsum] at hcard

theorem bubble_cwDist_ordered {L : ℕ} {a b : Fin L} (h : a < b) :
    bubbleCwDist a b = b.val - a.val ∧ bubbleCwDist b a = L + a.val - b.val := by
  have ha := a.isLt
  have hb := b.isLt
  have hval : a.val < b.val := h
  unfold bubbleCwDist
  constructor
  · rw [show b.val + L - a.val = (b.val - a.val) + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [show a.val + L - b.val = L + a.val - b.val by omega,
      Nat.mod_eq_of_lt (by omega)]

def BubbleSpaced (L k : ℕ) [NeZero L] :=
  {f : Fin (k + 1) ↪o Fin L //
    f 0 = 0 ∧ (∀ i : Fin k, (f i.castSucc).val + 5 ≤ (f i.succ).val) ∧
      (f (Fin.last k)).val + 5 ≤ L}

theorem bubble_gap_mono {L k : ℕ} {f : Fin (k + 1) → Fin L}
    (hsep : ∀ i : Fin k, (f i.castSucc).val + 5 ≤ (f i.succ).val) :
    Monotone (fun i => ((f i).val : ℤ) - 5 * (i.val : ℤ)) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  have h := hsep i
  change ((f i.castSucc).val : ℤ) - 5 * (i.val : ℤ) ≤
    ((f i.succ).val : ℤ) - 5 * ((i.val + 1 : ℕ) : ℤ)
  omega

theorem bubble_ordered_admissible {L k : ℕ} [NeZero L] (f : BubbleSpaced L k) :
    bubbleAdmissible L (Finset.univ.map f.val.toEmbedding) := by
  intro a ha b hb hab
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hb
  change 5 ≤ bubbleCwDist (f.val i) (f.val j)
  rcases lt_trichotomy i j with hij | heq | hji
  · have hg := bubble_gap_mono f.property.2.1 hij.le
    have hj : i.val < j.val := hij
    rw [(bubble_cwDist_ordered (f.val.strictMono hij)).1]
    change ((f.val i).val : ℤ) - 5 * (i.val : ℤ) ≤
      ((f.val j).val : ℤ) - 5 * (j.val : ℤ) at hg
    omega
  · exact (hab (congrArg f.val.toEmbedding heq)).elim
  · have hlast := f.property.2.2
    have hi : (f.val i).val ≤ (f.val (Fin.last k)).val := f.val.monotone (Fin.le_last i)
    rw [(bubble_cwDist_ordered (f.val.strictMono hji)).2]
    omega

noncomputable def bubbleSorted {L : ℕ} [NeZero L] {k : ℕ} (hL : 5 ≤ L) :
    ↥(bubbleMarkedAt (k + 1) (0 : Fin L)) ≃ BubbleSpaced L k := by
  classical
  refine
    { toFun := fun B => ?_
      invFun := fun f => ?_
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨⟨hadm, hc⟩, h0⟩ := (bubble_mem_markedAt 0 B.val).mp B.property
    let f := B.val.orderEmbOfFin hc
    have hf0 : f 0 = 0 := by
      obtain ⟨i, hi⟩ := (show (0 : Fin L) ∈ Set.range f by
        rw [Finset.range_orderEmbOfFin]
        exact h0)
      exact le_antisymm ((f.monotone (Fin.zero_le i)).trans_eq hi) (Fin.zero_le _)
    refine ⟨f, hf0, ?_, ?_⟩
    · intro i
      have hlt := f.strictMono ((Fin.castSucc_lt_succ (i := i)))
      have hd := hadm _ (B.val.orderEmbOfFin_mem hc i.castSucc) _
        (B.val.orderEmbOfFin_mem hc i.succ) hlt.ne
      rw [(bubble_cwDist_ordered hlt).1] at hd
      omega
    · by_cases hlast : f (Fin.last k) = 0
      · rw [hlast, Fin.val_zero]
        omega
      · have hd := hadm _ (B.val.orderEmbOfFin_mem hc (Fin.last k)) _ h0 hlast
        have hlt := lt_of_le_of_ne (Fin.zero_le (f (Fin.last k))) (Ne.symm hlast)
        rw [(bubble_cwDist_ordered hlt).2, Fin.val_zero] at hd
        omega
  · refine ⟨Finset.univ.map f.val.toEmbedding, (bubble_mem_markedAt 0 _).mpr ?_⟩
    exact ⟨⟨bubble_ordered_admissible f, by simp⟩,
      Finset.mem_map.mpr ⟨0, Finset.mem_univ _, f.property.1⟩⟩
  · intro B
    apply Subtype.ext
    exact B.val.map_orderEmbOfFin_univ _
  · intro f
    apply Subtype.ext
    symm
    exact Finset.orderEmbOfFin_unique' _ (fun i =>
      Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)

def BubbleOrdinary (M k : ℕ) [NeZero M] :=
  {f : Fin (k + 1) ↪o Fin M // f 0 = 0}

theorem bubble_position_lower {L k : ℕ} [NeZero L] (f : BubbleSpaced L k)
    (i : Fin (k + 1)) : 5 * i.val ≤ (f.val i).val := by
  have h := bubble_gap_mono f.property.2.1 (Fin.zero_le i)
  change ((f.val 0).val : ℤ) - 5 * (((0 : Fin (k + 1)).val : ℕ) : ℤ) ≤
    ((f.val i).val : ℤ) - 5 * (i.val : ℤ) at h
  simp [f.property.1] at h
  omega

theorem bubble_position_upper {L k : ℕ} [NeZero L] (f : BubbleSpaced L k)
    (i : Fin (k + 1)) : (f.val i).val + 5 * (k - i.val) + 5 ≤ L := by
  have h := bubble_gap_mono f.property.2.1 (Fin.le_last i)
  change ((f.val i).val : ℤ) - 5 * (i.val : ℤ) ≤
    ((f.val (Fin.last k)).val : ℤ) - 5 * (k : ℤ) at h
  have hlast := f.property.2.2
  have hi := i.isLt
  omega

noncomputable def bubbleShrink {L M k : ℕ} [NeZero L] [NeZero M]
    (hLM : L = M + 4 * (k + 1)) (f : BubbleSpaced L k) : BubbleOrdinary M k := by
  let g (i : Fin (k + 1)) : Fin M := ⟨(f.val i).val - 4 * i.val, by
    have := bubble_position_upper f i
    have := bubble_position_lower f i
    have := i.isLt
    omega⟩
  have hg : StrictMono g := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    change (f.val i.castSucc).val - 4 * i.val <
      (f.val i.succ).val - 4 * (i.val + 1)
    have hsep := f.property.2.1 i
    have hlo := bubble_position_lower f i.castSucc
    change 5 * i.val ≤ (f.val i.castSucc).val at hlo
    omega
  refine ⟨OrderEmbedding.ofStrictMono g hg, Fin.ext ?_⟩
  change (f.val 0).val - 4 * (0 : Fin (k + 1)).val = (0 : Fin M).val
  simp [f.property.1]

noncomputable def bubbleExpand {L M k : ℕ} [NeZero L] [NeZero M]
    (hLM : L = M + 4 * (k + 1)) (f : BubbleOrdinary M k) : BubbleSpaced L k := by
  let g (i : Fin (k + 1)) : Fin L := ⟨(f.val i).val + 4 * i.val, by
    have := (f.val i).isLt
    have := i.isLt
    omega⟩
  have hg : StrictMono g := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hsep : (f.val i.castSucc).val < (f.val i.succ).val :=
      f.val.strictMono (Fin.castSucc_lt_succ (i := i))
    change (f.val i.castSucc).val + 4 * i.val < (f.val i.succ).val + 4 * (i.val + 1)
    omega
  refine ⟨OrderEmbedding.ofStrictMono g hg, Fin.ext ?_, ?_, ?_⟩
  · change (f.val 0).val + 4 * (0 : Fin (k + 1)).val = (0 : Fin L).val
    simp [f.property]
  · intro i
    have hsep : (f.val i.castSucc).val < (f.val i.succ).val :=
      f.val.strictMono (Fin.castSucc_lt_succ (i := i))
    change (f.val i.castSucc).val + 4 * i.val + 5 ≤
      (f.val i.succ).val + 4 * (i.val + 1)
    omega
  · have := (f.val (Fin.last k)).isLt
    change (f.val (Fin.last k)).val + 4 * k + 5 ≤ L
    omega

noncomputable def bubbleCompression {L M k : ℕ} [NeZero L] [NeZero M]
    (hLM : L = M + 4 * (k + 1)) : BubbleSpaced L k ≃ BubbleOrdinary M k where
  toFun := bubbleShrink hLM
  invFun := bubbleExpand hLM
  left_inv f := by
    apply Subtype.ext
    apply RelEmbedding.ext
    intro i
    apply Fin.ext
    change (f.val i).val - 4 * i.val + 4 * i.val = (f.val i).val
    have := bubble_position_lower f i
    omega
  right_inv f := by
    apply Subtype.ext
    apply RelEmbedding.ext
    intro i
    apply Fin.ext
    change (f.val i).val + 4 * i.val - 4 * i.val = (f.val i).val
    omega

noncomputable def bubbleOrdinarySets (M k : ℕ) [NeZero M] :
    Finset (Finset (Fin M)) :=
  ((Finset.univ : Finset (Fin M)).powersetCard (k + 1)).filter
    ({(0 : Fin M)} ⊆ ·)

theorem bubble_mem_ordinary {M k : ℕ} [NeZero M] (B : Finset (Fin M)) :
    B ∈ bubbleOrdinarySets M k ↔ B.card = k + 1 ∧ (0 : Fin M) ∈ B := by
  simp [bubbleOrdinarySets]

noncomputable def bubbleOrdinarySorted {M k : ℕ} [NeZero M] :
    ↥(bubbleOrdinarySets M k) ≃ BubbleOrdinary M k := by
  classical
  refine
    { toFun := fun B => ?_
      invFun := fun f => ?_
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨hc, h0⟩ := (bubble_mem_ordinary B.val).mp B.property
    let f := B.val.orderEmbOfFin hc
    have hf0 : f 0 = 0 := by
      obtain ⟨i, hi⟩ := (show (0 : Fin M) ∈ Set.range f by
        rw [Finset.range_orderEmbOfFin]
        exact h0)
      exact le_antisymm ((f.monotone (Fin.zero_le i)).trans_eq hi) (Fin.zero_le _)
    exact ⟨f, hf0⟩
  · refine ⟨Finset.univ.map f.val.toEmbedding, (bubble_mem_ordinary _).mpr ?_⟩
    exact ⟨by simp, Finset.mem_map.mpr ⟨0, Finset.mem_univ _, f.property⟩⟩
  · intro B
    apply Subtype.ext
    exact B.val.map_orderEmbOfFin_univ _
  · intro f
    apply Subtype.ext
    symm
    exact Finset.orderEmbOfFin_unique' _ (fun i =>
      Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)

theorem bubble_count_anchored {L k : ℕ} [NeZero L] (hspace : 5 * (k + 1) ≤ L) :
    (bubbleMarkedAt (k + 1) (0 : Fin L)).card =
      Nat.choose (L - 4 * (k + 1) - 1) k := by
  classical
  let M := L - 4 * (k + 1)
  have hM : 0 < M := by omega
  let _ : NeZero M := ⟨hM.ne'⟩
  have hLM : L = M + 4 * (k + 1) := by omega
  have hL : 5 ≤ L := by omega
  let e := ((bubbleSorted hL).trans (bubbleCompression hLM)).trans
    (bubbleOrdinarySorted (M := M) (k := k)).symm
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_coe] at hcard
  rw [hcard]
  unfold bubbleOrdinarySets
  rw [Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _)]
  · simp [M]
  · simp

theorem bubble_count_placements {L n : ℕ} [NeZero L] (hn : 1 ≤ n) (hspace : 5 * n ≤ L) :
    ((bubblePlacements L n).card : ℚ) =
      ((L : ℚ) / (n : ℚ)) * (Nat.choose (L - 4 * n - 1) (n - 1) : ℚ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hc := bubble_count_marked_centers L (k + 1)
  rw [bubble_count_anchored hspace] at hc
  have hq : ((bubblePlacements L (k + 1)).card : ℚ) * ((k + 1 : ℕ) : ℚ) =
      (L : ℚ) * (Nat.choose (L - 4 * (k + 1) - 1) k : ℚ) := by
    exact_mod_cast hc
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, div_mul_eq_mul_div]
  exact (eq_div_iff (by positivity)).mpr hq

theorem bubble_count_empty (L : ℕ) : (bubblePlacements L 0).card = 1 := by
  classical
  have h : bubblePlacements L 0 = {∅} := by
    ext B
    simp only [bubblePlacements, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.card_eq_zero, Finset.mem_singleton]
    exact ⟨And.right, fun he => ⟨by simp [he, bubbleAdmissible], he⟩⟩
  rw [h, Finset.card_singleton]

theorem bubbleB_zero (E : ℤ) : bubbleB 0 E = if E = 0 then 1 else 0 := by
  by_cases h : E = 0
  · subst E
    simp [bubbleB]
  · have habs : ¬ |E| ≤ (0 : ℤ) := by
      intro he
      obtain ⟨hlow, hupp⟩ := abs_le.mp he
      exact h (by omega)
    simp [bubbleB, habs, h]

theorem wishpool_solution : wishpool_target_prop := by
  intro L hL
  let _ : NeZero L := ⟨by omega⟩
  refine ⟨?_, fun n hn hle => bubble_coefficient_integral L n hn hle⟩
  intro E
  rw [bubble_grouped_by_size]
  have htrunc : (∑ n ∈ Finset.range (L + 1), (bubblePlacements L n).card * bubbleB n E) =
      ∑ n ∈ Finset.range (L / 5 + 1), (bubblePlacements L n).card * bubbleB n E := by
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro n _ hn
    have hempty : bubblePlacements L n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro B h
      obtain ⟨hadm, hc⟩ := (Finset.mem_filter.mp h).2
      have hbound := bubble_packing_bound hL B hadm
      apply hn
      exact Finset.mem_range.mpr (by omega)
    simp [hempty]
  rw [htrunc]
  have hrange : Finset.range (L / 5 + 1) = insert 0 (Finset.Icc 1 (L / 5)) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp), bubble_count_empty, one_mul, bubbleB_zero]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hlow, hupp⟩ := Finset.mem_Icc.mp hn
  rw [bubble_count_placements hlow (by omega)]
