module

public import Mott.Costs

/-! Signed permutations of the six labeled directions preserve every prefix price. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Plan

variable {a b c : Dir} {u v w : Word} {n m : ℕ}

/-- Each positive edge is paired with its negative direction. -/
def flip (d : Dir) : Dir :=
  ⟨if d.val%2=0 then d.val+1 else d.val-1,by split <;> omega⟩

@[simp] theorem flip_flip (a : Dir) : flip (flip a) = a := by
  apply Fin.ext; simp only [flip]; split_ifs <;> omega

theorem flip_ne (a : Dir) : flip a ≠ a := by
  intro e
  have := congrArg Fin.val e
  unfold flip at this; split at this <;> simp only at this <;> omega

@[simp] theorem axis_flip (a : Dir) : axis (flip a) = axis a := by
  apply Fin.ext; simp only [axis,flip]; split <;> omega

@[simp] theorem sign_flip (a : Dir) : sign (flip a) = - sign a := by
  unfold sign flip; simp only; split_ifs <;> norm_num <;> omega

theorem same_axis (a b : Dir) : axis a = axis b ↔ a = b ∨ a = flip b := by
  rw [Fin.ext_iff,Fin.ext_iff,Fin.ext_iff]
  simp only [axis,flip]
  split <;> omega

structure Frame where
  letter : Equiv.Perm Dir
  rev : ∀ a, letter (flip a) = flip (letter a)

namespace Frame

variable (f : Frame)

def id : Frame := ⟨Equiv.refl _,fun _ => rfl⟩

def inv : Frame :=
  ⟨f.letter.symm, fun a => f.letter.injective (by simp [f.rev])⟩

def seq (g : Frame) : Frame :=
  ⟨f.letter.trans g.letter,fun a => by simp [f.rev,g.rev]⟩

theorem axis_eq (a b : Dir) : axis (f.letter a) = axis (f.letter b) ↔ axis a = axis b := by
  rw [same_axis,← f.rev,f.letter.injective.eq_iff,f.letter.injective.eq_iff,same_axis]

def act (w : Word) : Word := w.map f.letter

@[simp] theorem length (w : Word) : (f.act w).length = w.length := List.length_map _

@[simp] theorem act_append (u v : Word) : f.act (u++v) = f.act u ++ f.act v :=
  List.map_append

@[simp] theorem act_one (a : Dir) : f.act [a] = [f.letter a] := rfl

@[simp] theorem id_act (w : Word) : id.act w = w := by simp [act,id]

@[simp] theorem seq_act (g : Frame) (w : Word) : (f.seq g).act w = g.act (f.act w) := by
  simp [seq,act,Function.comp_def]

@[simp] theorem inv_act (w : Word) : f.inv.act (f.act w) = w := by
  simp [act,inv,Function.comp_def]

theorem unit (a : Dir) : sign a * sign a = 1 := by unfold sign; split <;> norm_num

theorem signed_step (a b : Dir) :
    step (f.letter b) (axis (f.letter a)) = sign (f.letter a) * sign a * step b (axis a) := by
  by_cases h : axis a = axis b
  · rcases (same_axis _ _).mp h with rfl|rfl
    · simp [step,mul_assoc,unit]
    simp [step,f.rev,mul_assoc,unit]
  simp [step,Pi.single_eq_of_ne h,Pi.single_eq_of_ne (mt (f.axis_eq a b).mp h)]

theorem signed_finish (a : Dir) (w : Word) :
    finish (f.act w) (axis (f.letter a)) =
      sign (f.letter a) * sign a * finish w (axis a) := by
  induction w with
  | nil => simp [act,finish]
  | cons b w ih =>
    change step (f.letter b) (axis (f.letter a)) + finish (f.act w) (axis (f.letter a)) =
      sign (f.letter a) * sign a * (step b (axis a) + finish w (axis a))
    rw [f.signed_step,ih,mul_add]

theorem preserve (h : finish u = finish v) : finish (f.act u) = finish (f.act v) := by
  funext i
  let d : Dir := ⟨2*i.val,by omega⟩
  have e : axis (f.letter (f.letter.symm d)) = i := by
    rw [Equiv.apply_symm_apply]
    apply Fin.ext; simp [axis,d]
  rw [← e,f.signed_finish,f.signed_finish,h]

theorem finish_eq (u v : Word) : finish (f.act u) = finish (f.act v) ↔ finish u = finish v :=
  ⟨fun e => by simpa using f.inv.preserve e,f.preserve⟩

theorem pattern (w : Word) (n : ℕ) : Pattern (path n (f.act w)) (path n w) := by
  intro i j
  simp only [path,act,← List.map_take]
  exact f.finish_eq _ _

theorem mass_eq (r : Rates) (G : ℝ) (w : Word) : mass r G (f.act w) = mass r G w := by
  rw [mass,mass,f.length,scaled,scaled,(f.pattern _ _).same_integral]

theorem cap_eq (r : Rates) (G : ℝ) (w : Word) (k : ℕ) :
    cap (mass r G) (f.act w) k = cap (mass r G) w k := by
  rw [cap,cap,← f.mass_eq r G (w.take (k-1) ++ [0]),act_append,act_one,act,← List.map_take]
  exact mass_last _ _ _ _ _

end Frame

def trade (a b d : Dir) :=
  if d = a then b else if d = flip a then flip b
  else if d = b then a else if d = flip b then flip a else d

theorem trade_invol : ∀ a b d : Dir, trade a b (trade a b d) = d := by decide +kernel

theorem trade_flip : ∀ a b d : Dir, trade a b (flip d) = flip (trade a b d) := by decide +kernel

def swap (a b : Dir) : Frame :=
  ⟨⟨trade a b,trade a b,trade_invol a b,trade_invol a b⟩,trade_flip a b⟩

@[simp] theorem swap_left (a b : Dir) : (swap a b).letter a = b := by
  change trade a b a = b
  simp [trade]

theorem swap_fixed (ha : axis c ≠ axis a) (hb : axis c ≠ axis b) : (swap a b).letter c = c := by
  change trade a b c = c
  rw [Ne,same_axis,not_or] at ha hb
  simp [trade,ha.1,ha.2,hb.1,hb.2]

end Mott.Walk.Plan
