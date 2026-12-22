import Target
import Mathlib

open SimpleGraph Finset

private theorem nextIndex_eq_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    ZhanLongest.nextIndex i = i + 1 := by
  apply Fin.ext
  simp [ZhanLongest.nextIndex, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]

private theorem allowed_is_adj {V : Type} {G : SimpleGraph V} {a b v x y : V}
    {P : G.Walk a b} {C : G.Walk v v} {tag : Fin 3}
    (h : ZhanLongest.edgeAllowed P C x y tag) (hn : tag ≠ 2) : G.Adj x y := by
  fin_cases tag
  · exact h
  · exact P.adj_of_mem_edges h.1
  · exact (hn rfl).elim

private theorem allowed_new_edge {V : Type} {G : SimpleGraph V} {a b v x y : V}
    {P : G.Walk a b} {C : G.Walk v v}
    (h : ZhanLongest.edgeAllowed P C x y 2) : s(x,y) = s(a,b) := h

private theorem path_from_word {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]
    (vertices : Fin n → V) (hinj : Function.Injective vertices)
    (hchain : ∀ (i : ℕ) (hi : i + 1 < n),
      G.Adj (vertices ⟨i, by omega⟩) (vertices ⟨i+1,hi⟩)) :
    ∃ (u v : V) (P : G.Walk u v), P.IsPath ∧ P.length + 1 = n := by
  let l := List.ofFn vertices
  have hn : l ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp [l, NeZero.ne n] at hlen
  let P := Walk.ofSupport l hn (List.isChain_ofFn.mpr hchain)
  have hs : P.support = l := Walk.support_ofSupport _ _
  refine ⟨_, _, P, Walk.IsPath.mk' (by rw [hs]; exact List.nodup_ofFn_ofInjective hinj), ?_⟩
  rw [← Walk.length_support, hs, List.length_ofFn]

private theorem cycle_from_word {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (vertices : Fin n → V) (hinj : Function.Injective vertices)
    (hchain : ∀ i, G.Adj (vertices i) (vertices (ZhanLongest.nextIndex i))) :
    ∃ (u : V) (C : G.Walk u u), C.IsCycle ∧ C.length = n := by
  let l := List.ofFn vertices
  have hl : l ≠ [] := by
    intro he
    have := congrArg List.length he
    simp [l, NeZero.ne n] at this
  let w := l ++ [vertices 0]
  have hw : w ≠ [] := by simp [w]
  have hhead : w.head hw = vertices 0 := by
    rw [show w.head hw = l.head hl by simp [w, List.head_append_of_ne_nil hl]]
    have hlen : 0 < l.length := List.length_pos_of_ne_nil hl
    rw [List.head_eq_getElem_zero]
    simp [l]
  have hlast : w.getLast hw = vertices 0 := by simp [w]
  have hc : w.IsChain G.Adj := by
    unfold w
    apply List.IsChain.append
    · apply List.isChain_ofFn.mpr
      intro i hi
      have he : ZhanLongest.nextIndex (⟨i, by omega⟩ : Fin n) = ⟨i+1,hi⟩ := by
        apply Fin.ext
        simp [ZhanLongest.nextIndex, Nat.mod_eq_of_lt hi]
      rw [← he]
      exact hchain _
    · simp
    · intro u hu v hv
      have hv' : v = vertices 0 := by simpa [eq_comm] using hv
      have hu' : u = vertices ⟨n-1,by omega⟩ := by
        have he : l.getLast? = some (vertices ⟨n-1,by omega⟩) := by
          rw [List.getLast?_eq_getElem?]
          simp [l, show n-1 < n by omega]
        rw [he] at hu
        simpa [eq_comm] using hu
      subst u
      subst v
      have he : ZhanLongest.nextIndex (⟨n-1,by omega⟩ : Fin n) = 0 := by
        apply Fin.ext
        simp [ZhanLongest.nextIndex, show n-1+1=n by omega]
      rw [← he]
      exact hchain _
  let C := (Walk.ofSupport w hw hc).copy hhead hlast
  have hs : C.support = w := by simp [C]
  have hlen : C.length = n := by
    have h := Walk.length_support C
    rw [hs] at h
    simpa [w, l] using h.symm
  have hdrop : C.dropLast.IsPath := by
    apply Walk.IsPath.mk'
    rw [Walk.support_dropLast (by rw [Walk.not_nil_iff_lt_length, hlen]; omega), hs]
    simpa [w, l] using List.nodup_ofFn_ofInjective hinj
  exact ⟨_, C, Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨hdrop, by omega⟩, hlen⟩

private theorem new_tag_at_most_one {V : Type} {G : SimpleGraph V} {a b v : V}
    {P : G.Walk a b} {C : G.Walk v v} {n : ℕ} (vertices : Fin n → V) (tag : Fin n → Fin 3)
    (hinj : Function.Injective (fun i => (s(vertices i, vertices (ZhanLongest.nextIndex i)), tag i)))
    (hallow : ∀ i, ZhanLongest.edgeAllowed P C (vertices i) (vertices (ZhanLongest.nextIndex i)) (tag i))
    {i j : Fin n} (hi : tag i = 2) (hj : tag j = 2) : i = j := by
  have hnew (k : Fin n) (hk : tag k = 2) : s(vertices k, vertices (ZhanLongest.nextIndex k)) = s(a,b) := by
    have hh := hallow k
    rw [hk] at hh
    exact allowed_new_edge hh
  apply hinj
  exact Prod.ext ((hnew i hi).trans (hnew j hj).symm) (hi.trans hj.symm)

private theorem path_after_new_edge {V : Type} {G : SimpleGraph V} {a b v : V}
    {P : G.Walk a b} {C : G.Walk v v} {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (vertices : Fin n → V) (tag : Fin n → Fin 3) (hvertices : Function.Injective vertices)
    (hedges : Function.Injective (fun i => (s(vertices i, vertices (ZhanLongest.nextIndex i)), tag i)))
    (hallow : ∀ i, ZhanLongest.edgeAllowed P C (vertices i) (vertices (ZhanLongest.nextIndex i)) (tag i))
    (j : Fin n) (hj : tag j = 2) : ∃ (u z : V) (Q : G.Walk u z), Q.IsPath ∧ Q.length + 1 = n := by
  let shifted := fun i : Fin n => ZhanLongest.nextIndex j + i
  apply path_from_word (vertices ∘ shifted) (hvertices.comp (add_right_injective _))
  intro i hi
  let u : Fin n := ⟨i, by omega⟩
  let w : Fin n := ⟨i+1, hi⟩
  have hw : ZhanLongest.nextIndex u = w := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt hi
  have he : ZhanLongest.nextIndex (shifted u) = shifted w := by
    rw [← hw, nextIndex_eq_add_one hn, nextIndex_eq_add_one hn]
    simp only [shifted, add_assoc]
  have hnot : tag (shifted u) ≠ 2 := by
    intro htag
    have hj' := new_tag_at_most_one vertices tag hedges hallow htag hj
    have heq : (1 : Fin n) + u = 0 := by
      dsimp only [shifted] at hj'
      rw [nextIndex_eq_add_one hn] at hj'
      have hsum : j + (1 + u) = j + 0 := by simpa [shifted,add_assoc] using hj'
      exact add_left_cancel hsum
    have hne : w ≠ (0 : Fin n) := by
      intro hz
      have hh := congrArg Fin.val hz
      simp [w] at hh
    apply hne
    rw [← hw, nextIndex_eq_add_one hn, add_comm]
    exact heq
  change G.Adj (vertices (shifted u)) (vertices (shifted w))
  rw [← he]
  exact allowed_is_adj (hallow (shifted u)) hnot

theorem wishpool_solution : wishpool_target_prop := by
  intro V fintype decEq G k hk hg a b v P C hP hC n hn vertices tag hv he ha
  let inst : NeZero n := ⟨by omega⟩
  have hlen := hC.1.three_le_length
  by_cases hnew : ∃ j, tag j = 2
  · obtain ⟨j,hj⟩ := hnew
    obtain ⟨u,z,Q,hQ,hQlen⟩ := path_after_new_edge hn vertices tag hv he ha j hj
    have hle := hP.2 u z Q hQ
    have hs : (∑ i : Fin n, if tag i = 2 then (C.length : ℤ) - (P.length : ℤ) else 1) =
        (C.length : ℤ) - (P.length : ℤ) + (n : ℤ) - 1 := by
      have hf (i : Fin n) : (if tag i = 2 then (C.length : ℤ) - (P.length : ℤ) else 1) =
          1 + if i = j then (C.length : ℤ) - (P.length : ℤ) - 1 else 0 := by
        by_cases h : i = j
        · subst i
          simp [hj]
        · have ht : tag i ≠ 2 := fun htag => h (new_tag_at_most_one vertices tag he ha htag hj)
          simp [h,ht]
      simp_rw [hf]
      rw [sum_add_distrib, sum_ite_eq', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp
      ring
    rw [hs]
    omega
  · have hnone (i : Fin n) : tag i ≠ 2 := fun h => hnew ⟨i,h⟩
    simp_rw [ite_eq_right (hnone _)]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    by_cases hshort : n = 2
    · omega
    · obtain ⟨u,D,hD,hDlen⟩ := cycle_from_word (by omega) vertices hv
        (fun i => allowed_is_adj (ha i) (hnone i))
      have hle := hC.2 u D hD
      omega
