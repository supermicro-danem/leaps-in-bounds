import LeapsInBounds.Statements.BookRamsey

/-!
# The book Ramsey bound R(B₁, B₁) ≤ 6

This is the triangle argument used in the repository's `Ramsey33` proof,
with each triangle recorded directly as a one-page book.
-/

namespace LeapsInBounds.Proofs.BookRamsey11

open LeapsInBounds.BookRamsey SimpleGraph

private theorem book_of_triangle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    HasBook G 1 := by
  refine ⟨a, b, hab, {c}, Finset.card_singleton c, ?_⟩
  intro w hw
  have hwc := Finset.mem_singleton.mp hw
  subst w
  exact ⟨hac, hbc⟩

private theorem book_of_three_neighbors {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    HasBook G 1 ∨ HasBook Gᶜ 1 := by
  classical
  by_cases h₁ : G.Adj a b
  · exact .inl (book_of_triangle ha hb h₁)
  by_cases h₂ : G.Adj a c
  · exact .inl (book_of_triangle ha hc h₂)
  by_cases h₃ : G.Adj b c
  · exact .inl (book_of_triangle hb hc h₃)
  exact .inr (book_of_triangle
    ((compl_adj G a b).mpr ⟨hab, h₁⟩)
    ((compl_adj G a c).mpr ⟨hac, h₂⟩)
    ((compl_adj G b c).mpr ⟨hbc, h₃⟩))

/-- Of the five other vertices, at least three are neighbors of vertex zero
in the graph or in its complement. -/
theorem upper : UpperBound 1 1 6 := by
  intro G
  classical
  let others := Finset.univ.erase (0 : Fin 6)
  have hcard := Finset.card_filter_add_card_filter_not (s := others) (G.Adj 0)
  have hothers : others.card = 5 := by
    simp [others]
  rw [hothers] at hcard
  by_cases hN : 2 < (others.filter (G.Adj 0)).card
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hN
    simp only [Finset.mem_filter] at ha hb hc
    exact book_of_three_neighbors G ha.2 hb.2 hc.2 hab hac hbc
  · have hM : 2 < (others.filter fun w => ¬ G.Adj 0 w).card := by omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hM
    simp only [Finset.mem_filter, others, Finset.mem_erase] at ha hb hc
    have h := book_of_three_neighbors Gᶜ
      ((compl_adj G 0 a).mpr ⟨Ne.symm ha.1.1, ha.2⟩)
      ((compl_adj G 0 b).mpr ⟨Ne.symm hb.1.1, hb.2⟩)
      ((compl_adj G 0 c).mpr ⟨Ne.symm hc.1.1, hc.2⟩) hab hac hbc
    rw [compl_compl] at h
    exact h.symm

end LeapsInBounds.Proofs.BookRamsey11
