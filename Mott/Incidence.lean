module

public import Mott.Ribbon

/-! Allowed cuts, vacancy walls and the exact decomposition of each local occupation. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ}

open Walk Walk.Advance Switching

variable {V : Type} [Fintype V] [DecidableEq V]
  {D : Film V (Site L)} {h : ℕ → Site L → ℕ} {w : Wiring V} {p : V} {x : Route L n}

namespace Ribbon

variable (R : Ribbon D p w x)



theorem open_particles (t : ℕ) (c : Site L) :
    (D.particles w t c).filter (live p w) =
      ((up (R.cut t)).filter (fun i => x i = c)).image (vert p w) := by
  ext v
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨ha,hv⟩
    obtain ⟨i,rfl⟩ := R.enumerate hv
    exact ⟨i,mem_filter.mpr ((R.particle_iff _ _ _).mp ha),rfl⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨(R.particle_iff _ _ _).mpr (mem_filter.mp hi),R.living _⟩

theorem open_holes (t : ℕ) (c : Site L) :
    (D.holes w t c).filter (live p w) =
      ((down (R.cut t)).filter (fun i => x i = c)).image (vert p w) := by
  ext v
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨ha,hv⟩
    obtain ⟨i,rfl⟩ := R.enumerate hv
    exact ⟨i,mem_filter.mpr ((R.hole_iff _ _ _).mp ha),rfl⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨(R.hole_iff _ _ _).mpr (mem_filter.mp hi),R.living _⟩

theorem many (t : ℕ) (c : Site L) :
    pile x (R.cut t) c + ((D.particles w t c).filter fun i => ¬live p w i).card =
    (D.particles w t c).card := by
  have h := card_filter_add_card_filter_not (s := D.particles w t c) (live p w)
  rw [R.open_particles,card_image_of_injective _ R.injective] at h
  exact h

omit [DecidableEq V] in
theorem empty_site (r : D.Runs h) {t : ℕ} {i : Fin n} (hi : i ∈ down (R.cut t)) :
    h t (x i) = 0 := by
  have hm := (R.hole_iff i t (x i)).mpr ⟨hi,rfl⟩
  have hh := card_pos.mpr ⟨_,hm⟩
  rw [r.holes R.good] at hh
  omega

omit [DecidableEq V] in
theorem ok (r : D.Runs h) (t : ℕ) : allowed x (R.cut t) := by
  rw [allowed,decide_eq_true_eq]
  intro i hi j hj he
  have hem := R.empty_site r hi
  rcases mem_union.mp hj with hu|hd
  · have hv := (R.particle_iff j t (x i)).mpr ⟨hu,he⟩
    have hc := card_pos.mpr ⟨_,hv⟩
    rw [r.particles R.good,hem] at hc
    omega
  have ha := (R.hole_iff i t (x i)).mpr ⟨hi,rfl⟩
  have hb := (R.hole_iff j t (x i)).mpr ⟨hd,he⟩
  apply R.injective
  exact card_le_one.mp (by rw [r.holes R.good]; omega : (D.holes w t (x i)).card ≤ 1)
    _ ha _ hb

theorem few (r : D.Runs h) (t : ℕ) (c : Site L) :
    (if c ∈ holes x (R.cut t) then 1 else 0) +
    ((D.holes w t c).filter fun i => ¬live p w i).card = 1 - h t c := by
  have hc := card_filter_add_card_filter_not (s := D.holes w t c) (live p w)
  rw [r.holes R.good t c] at hc
  rw [← hc]
  congr 1
  have he : 0 < ((D.holes w t c).filter (live p w)).card ↔ c ∈ holes x (R.cut t) := by
    rw [R.open_holes,card_image_of_injective _ R.injective]
    simp [card_pos,Finset.Nonempty,holes]
  split
  next hm =>
    have := he.mpr hm
    omega
  next hm =>
    have := mt he.mp hm
    omega

theorem recombine (r : D.Runs h) (t : ℕ) (c : Site L) :
    h t c + (if c ∈ holes x (R.cut t) then 1 else 0) =
      D.back p w t c + pile x (R.cut t) c := by
  have h1 := R.many t c
  rw [r.particles R.good] at h1
  have h2 := R.few r t c
  have hb : D.back p w t c = 1 + ((D.particles w t c).filter fun i => ¬live p w i).card -
      ((D.holes w t c).filter fun i => ¬live p w i).card := by
    rw [Film.back,Film.stock]
    have eq (s : Finset V) (f : V → Prop) (a b : DecidablePred f) :
        @Finset.filter V f a s = @Finset.filter V f b s := by rw [Subsingleton.elim a b]
    apply congrArg₂ Nat.sub
    · apply congrArg (1 + ·)
      apply congrArg Finset.card
      exact eq _ _ _ _
    · apply congrArg Finset.card
      exact eq _ _ _ _
  rw [hb]
  omega

theorem frozen (r : D.Runs h) (t : ℕ) (c : Site L) (hc : c ∈ holes x (R.cut t)) :
    h t c = 0 ∧ D.back p w t c = 1 ∧ pile x (R.cut t) c = 0 := by
  have hp := disjoint_left.mp (apart x _ (R.ok r t)) hc
  have he := R.recombine r t c
  rw [ite_eq_left hc] at he
  have hn := mt (pile_pos x (R.cut t) c).mp hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  have := R.empty_site r hi
  omega

theorem valid (r : D.Runs h) (t : ℕ) {m : Fock L N} (hm : occ m = D.back p w t) :
    admissible (holes x (R.cut t)) (particles x (R.cut t)) m := by
  constructor
  · intro c hc
    rw [hm]; exact (R.frozen r t c hc).2.1
  intro c hc
  rw [hm]
  have he := R.recombine r t c
  have h1 := R.many t c
  rw [r.particles R.good] at h1
  have := (pile_pos _ _ _).mpr hc
  omega

end Ribbon

end Mott.Bath
