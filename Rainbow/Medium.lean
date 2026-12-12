import Rainbow.Incidence

/-! Bounds for sizes of the colour classes at a vertex outside its list. -/

open Finset
namespace Rainbow.Layer
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S : Finset V} {B : Finset C} {c : V → V → C} {D : V → Finset C}
  {b A q L : ℕ} {w : V}

omit [DecidableEq V] in
private lemma join_col (G : Lists c S q D) (hw : w ∈ S)
    {I : Finset C} {u y : V} (hu : u ∈ S) (hy : y ∈ S)
    (wu : w ≠ u) (wy : w ≠ y) (du : c w u ∉ D w) (dy : c w y ∉ D w)
    (iu : c w u ∈ I) (iy : c w y ∈ I) (ne : c w u ≠ c w y) :
    c u y ∈ I ∪ D w := by
  by_cases a : c w u = c u y
  · exact mem_union_left _ (a ▸ iu)
  by_cases d : c w y = c u y
  · exact mem_union_left _ (d ▸ iy)
  have uy : u ≠ y := fun e => ne (congrArg (c w) e)
  have hit := G.cover w hw u hu y hy ⟨hu,hy,wu,wy,uy,ne,a,d⟩
  exact mem_union_right _ ((hit.resolve_left du).resolve_left dy)

private lemma one_large (H : Caps c S B b A) (G : Lists c S q D) (hw : w ∈ S)
    {i j : C} (di : i ∉ D w) (dj : j ∉ D w)
    (hi : (4*(q+1)+8)*b < (nbr c S {i} w).card)
    (hj : (4*(q+1)+8)*b < (nbr c S {j} w).card) : i = j := by
  by_contra ne
  let I : Finset C := {i,j}
  have sub : nbr c S {i} w ×ˢ nbr c S {j} w ⊆ pairs c S (I ∪ D w) := by
    rintro ⟨u,y⟩ h
    obtain ⟨a,d⟩ := mem_product.mp h
    obtain ⟨hu,wu,f⟩ := mem_nbr.mp a
    obtain ⟨hy,wy,g⟩ := mem_nbr.mp d
    have fi : c w u = i := mem_singleton.mp f
    have gj : c w y = j := mem_singleton.mp g
    have t : c w u ≠ c w y := by rwa [fi,gj]
    exact mem_pairs.mpr ⟨hu,hy,fun e => t (congrArg (c w) e),
      join_col G hw hu hy wu wy (by rwa [fi]) (by rwa [gj])
        (by simp [I,fi]) (by simp [I,gj]) t⟩
  have ci : I.card ≤ 2 := by simp [I,ne]
  have lim : (I ∪ D w).card ≤ 2+q :=
    (card_union_le _ _).trans (Nat.add_le_add ci (G.size w))
  have prod := card_le_card sub
  rw [card_product] at prod
  have le := prod.trans ((mass_bound c S (I ∪ D w) A (fun i _ => H.all i)).trans
    (Nat.mul_le_mul lim (Nat.mul_le_mul_left 2 H.sq)))
  have hb : b ≤ (nbr c S {j} w).card := by
    linarith only [hj,Nat.zero_le (q*b),Nat.zero_le b]
  have low := Nat.mul_lt_mul_of_pos_right hi H.pos
  linarith only [low, le, Nat.mul_le_mul_left (nbr c S {i} w).card hb,
    Nat.zero_le (q*b^2), Nat.zero_le (b^2)]

/-- Add at most one colour at each vertex, leaving no very large unlisted class. -/
lemma augment (H : Caps c S B b A) (G : Lists c S q D) :
    ∃ E, Lists c S (q+1) E ∧ (∀ w, D w ⊆ E w) ∧
      ∀ w ∈ S, ∀ i ∉ E w, (nbr c S {i} w).card ≤ (4*(q+1)+8)*b := by
  have each (v : V) : ∃ J : Finset C, J.card ≤ q+1 ∧ D v ⊆ J ∧
      (v ∈ S → ∀ i ∉ J, (nbr c S {i} v).card ≤ (4*(q+1)+8)*b) := by
    by_cases h : ∃ i ∉ D v, (4*(q+1)+8)*b < (nbr c S {i} v).card
    · obtain ⟨i,di,hi⟩ := h
      refine ⟨insert i (D v), ?_, subset_insert _ _, ?_⟩
      · exact (card_insert_le i (D v)).trans (Nat.add_le_add_right (G.size v) 1)
      intro hv j hj
      have dj : j ∉ D v := fun h => hj (mem_insert_of_mem h)
      exact le_of_not_gt fun ht => hj (mem_insert.mpr (Or.inl (one_large H G hv dj di ht hi)))
    refine ⟨D v, (G.size v).trans (Nat.le_succ _), Subset.rfl, ?_⟩
    intro _ i di
    exact le_of_not_gt fun hi => h ⟨i,di,hi⟩
  choose E hE hs hlim using each
  refine ⟨E,⟨hE,?_⟩,hs,hlim⟩
  intro v hv x hx y hy t
  exact (G.cover v hv x hx y hy t).imp (fun a => hs v a)
    (Or.imp (fun a => hs v a) (fun a => hs v a))

noncomputable def slice (c : V → V → C) (S : Finset V) (D : V → Finset C) (A L : ℕ) (w : V) :=
  S.filter fun u => w ≠ u ∧ c w u ∉ D w ∧ A < L*(nbr c S {c w u} w).card

/-- Unlisted classes of degree greater than A/L have bounded total size. -/
lemma slice_card (H : Caps c S B b A) (G : Lists c S q D) (hL : b ≤ L) (hw : w ∈ S)
    (lim : ∀ i ∉ D w, (nbr c S {i} w).card ≤ (4*q+8)*b) :
    (slice c S D A L w).card ≤ (8*q+16)*L := by
  let T := slice c S D A L w
  let I := T.image (c w)
  have st : T ⊆ S := filter_subset _ _
  have sizes : I.card*A ≤ L*T.card := by
    calc
      _ = ∑ _i ∈ I, A := by simp
      _ ≤ ∑ i ∈ I, L * (T.filter (fun u => c w u = i)).card := by
        apply sum_le_sum
        intro i hi
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
        obtain ⟨_,_,dy,big⟩ := mem_filter.mp hy
        apply big.le.trans
        apply Nat.mul_le_mul_left
        apply card_le_card
        intro u hu
        obtain ⟨a,d,e⟩ := mem_nbr.mp hu
        have f := mem_singleton.mp e
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,d,by rwa [f],by rwa [f]⟩,f⟩
      _ ≤ _ := by
        rw [← mul_sum, sum_card_fiberwise_eq_card_filter]
        exact Nat.mul_le_mul_left _ (card_filter_le _ _)
  have row (u : V) (hu : u ∈ T) :
      T.card ≤ (4*q+8)*L + (nbr c T (I ∪ D w) u).card := by
    obtain ⟨us,wu,du,_⟩ := mem_filter.mp hu
    have sub : T ⊆ nbr c S {c w u} w ∪ nbr c T (I ∪ D w) u := by
      intro y hy
      obtain ⟨ys,wy,dy,_⟩ := mem_filter.mp hy
      by_cases eq : c w u = c w y
      · exact mem_union_left _ (mem_nbr.mpr ⟨ys,wy,mem_singleton.mpr eq.symm⟩)
      exact mem_union_right _ (mem_nbr.mpr ⟨hy,fun e => eq (congrArg (c w) e),
        join_col G hw us ys wu wy du dy (mem_image_of_mem _ hu) (mem_image_of_mem _ hy) eq⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right ((lim _ du).trans (Nat.mul_le_mul_left _ hL)) _))
  have total := sum_le_sum row
  rw [sum_add_distrib, ← mass_rows] at total
  simp only [sum_const, smul_eq_mul] at total
  have cI := (card_union_le I (D w)).trans (Nat.add_le_add_left (G.size w) _)
  have large := (mass_bound c T (I ∪ D w) A
    (fun i _ => (H.sub st Subset.rfl).all i)).trans (Nat.mul_le_mul_right _ cI)
  have cap : A ≤ L^2 := H.sq.trans (by gcongr)
  change T.card ≤ _
  by_contra! bad
  have tl : L ≤ T.card := by linarith only [bad,Nat.zero_le (q*L),Nat.zero_le L]
  have alt : A ≤ L*T.card := cap.trans (by rw [sq]; exact Nat.mul_le_mul_left L tl)
  have pt : 0 < T.card := H.pos.trans (hL.trans tl)
  linarith only [total,large,sizes,Nat.mul_le_mul_left q alt,
    Nat.mul_lt_mul_of_pos_right bad pt,Nat.zero_le (q*L*T.card),Nat.zero_le (L*T.card)]

end Rainbow.Layer
