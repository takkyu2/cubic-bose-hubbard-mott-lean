module

public import Mott.Costed

/-! Recover each oriented edge from its starting site and direction, keeping both labels at side two. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ}

open Walk Walk.Advance Switching

variable {V : Type} [Fintype V] [DecidableEq V]
  {D : Film V (Site L)} {h : ℕ → Site L → ℕ} {w : Wiring V} {p : V} {x : Route L n}

def direction (e : Edge L) : Dir :=
  ⟨2*e.1.val + if e.2.1 then 0 else 1,by have := e.1.isLt; unfold Axis at *; split <;> omega⟩

def reconstruct (z : Site L) (d : Dir) : Edge L :=
  if d.val % 2 = 0 then (axis d,true,z) else (axis d,false,z-Mott.step L (axis d))

theorem axis_direction (e : Edge L) : axis (direction e) = e.1 := by
  apply Fin.ext
  simp only [axis,direction]
  split <;> omega

theorem direction_even (e : Edge L) : (direction e).val % 2 = 0 ↔ e.2.1 := by
  simp only [direction]
  split <;> simp_all

theorem recover_edge (e : Edge L) : reconstruct (src e) (direction e) = e := by
  rw [reconstruct,axis_direction]
  rcases e with ⟨j,b,z⟩
  cases b <;> simp [direction_even,src]

theorem goes_to (e : Edge L) : hopTo (src e) (direction e) = dst e := by
  rw [hopTo,jump_dir,axis_direction]
  rcases e with ⟨j,b,z⟩
  cases b <;> simp [direction_even,src,dst]

namespace Bonds

variable (B : Bonds D p)

def word (w : Wiring V) (k : ℕ) : Steps k :=
  fun i => direction (B.edge (node p w (i.val+1)))

omit [Fintype V] [DecidableEq V]

theorem middle {i : ℕ} (hp : period p w = n+1) (hi : i < n) :
    node p w (i+1) ≠ p := fun he => Nat.succ_ne_zero _
      (rank_start (show i+1 < period p w from by omega) he)

theorem loc {z : Site L} (hw : Good D.board w) (hp : period p w = n+1)
    (hz : D.site (.inl p) = z) (i : Fin (n+1)) :
    D.site (.inl (node p w i)) = route z (B.word w n) i := by
  induction i using Fin.induction with
  | zero => simpa [route_zero] using hz
  | succ i ih =>
    rw [route_hop,← ih]
    have hn := middle hp i.isLt
    have he := (show D.allows (node p w i) (w (node p w i)) from hw (node p w i)).1
    rw [← node_next,B.out _ hn] at he
    change D.site (.inl (node p w (i.val+1))) = hopTo (D.site (.inl (node p w i))) _
    rw [he,B.into _ hn]
    exact (goes_to _).symm

theorem endpoint {z : Site L} (hw : Good D.board w) (hp : period p w = n+1)
    (hz : D.site (.inl p) = z) :
    route z (B.word w n) (Fin.last n) = D.site (.inr p) := by
  rw [← B.loc hw hp hz]
  have he := (show D.allows (node p w n) (w (node p w n)) from hw _).1
  rw [← node_next,← hp,node_period] at he
  exact he

theorem recover {z : Site L} (hw : Good D.board w) (hp : period p w = n+1)
    (hz : D.site (.inl p) = z) (i : Fin n) :
    reconstruct (route z (B.word w n) i.castSucc) (B.word w n i) =
      B.edge (node p w (i.val+1)) := by
  have he := (show D.allows (node p w i) (w (node p w i)) from hw _).1
  rw [← node_next,B.out _ (middle hp i.isLt)] at he
  rw [← B.loc hw hp hz]
  change reconstruct (D.site (.inl (node p w i))) _ = _
  rw [he]
  exact recover_edge _

def moment (D : Film V (Site L)) (p : V) (w : Wiring V) (n : ℕ) : Event (n+1) → ℕ :=
  Fin.snoc (fun i : Fin (n+1) => D.time (.inl (node p w i))) (D.time (.inr p))

theorem start_moment (D : Film V (Site L)) (p : V) (w : Wiring V) (i : Fin (n+1)) :
    moment D p w n i.castSucc = D.time (.inl (node p w i)) := Fin.snoc_castSucc _ _ _

theorem end_moment (D : Film V (Site L)) (p : V) (w : Wiring V) (n : ℕ) :
    moment D p w n (Fin.last (n+1)) = D.time (.inr p) := Fin.snoc_last _ _

include B in
theorem moments_inj (hp : period p w = n+1) : Function.Injective (moment D p w n) := by
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · exact fun _ => rfl
  · simp only [end_moment,start_moment]
    exact fun h => (B.no_drop _ h.symm).elim
  · simp only [end_moment,start_moment]
    exact fun h => (B.no_drop _ h).elim
  rename_i i j
  rw [start_moment,start_moment]
  intro he
  have h := node_inj p w (show i.val < period p w by rw [hp]; exact i.isLt)
    (show j.val < period p w by rw [hp]; exact j.isLt) (D.up_inj he)
  rw [Fin.ext h]

def traverse {z : Site L} (hw : Good D.board w) (hp : period p w = n+1)
    (hz : D.site (.inl p) = z) : Ribbon D p w (route z (B.word w n)) where
  good := hw
  span := hp
  atSite := B.loc hw hp hz
  time := moment D p w n
  unique := B.moments_inj hp
  start := fun i => (start_moment D p w i).symm
  stop := by
    intro i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last,end_moment,Fin.val_last,← node_next,← hp,node_period]
    | cast i =>
      rw [← Fin.castSucc_succ,start_moment,Fin.val_castSucc,← node_next,Fin.val_succ,
        B.together _ (middle hp i.isLt)]

end Bonds

end Mott.Bath
