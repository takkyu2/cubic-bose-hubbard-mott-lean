module

public import Mathlib

/-! Weighted words on the six directed edges, with conditioning by finite averaging. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk

abbrev Dir := Fin 6
abbrev Word := List Dir
abbrev Val := Word → ℝ

def avg (f : Dir → ℝ) : ℝ := (∑ a, f a)/6

theorem avg_le {f h : Dir → ℝ} (hle : ∀ a, f a ≤ h a) : avg f ≤ avg h :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => hle a) (by norm_num)

theorem avg_const (x : ℝ) : avg (fun _ => x) = x := by
  simp [avg,Dir]

theorem avg_const_mul (x : ℝ) (f : Dir → ℝ) :
    avg (fun a => x * f a) = x * avg f := by
  rw [avg,avg,← mul_sum,mul_div_assoc]

theorem avg_congr {f h : Dir → ℝ} (he : ∀ a, f a = h a) : avg f = avg h := by
  rw [funext he]

def fill : ℕ → Val → Val :=
  Nat.rec (motive := fun _ => Val → Val) id (fun _ D f w => avg (fun a => D f (w++[a])))

theorem fill0 (f : Val) (w : Word) : fill 0 f w = f w := rfl

theorem fill_step (n : ℕ) (f : Val) (w : Word) :
    fill (n+1) f w = avg (fun a => fill n f (w++[a])) := rfl

theorem fill_congr (n : ℕ) (f h : Val) (w : Word)
    (he : ∀ u : Word, u.length = n → f (w++u) = h (w++u)) :
    fill n f w = fill n h w := by
  induction n generalizing w with
  | zero => simpa [fill0] using he [] rfl
  | succ n ih =>
    rw [fill_step,fill_step]
    exact avg_congr fun a => ih _ fun u hu => by simpa using he (a::u) (by simp [hu])

theorem fill_le (n : ℕ) (f h : Val) (w : Word)
    (he : ∀ u : Word, u.length = n → f (w++u) ≤ h (w++u)) :
    fill n f w ≤ fill n h w := by
  induction n generalizing w with
  | zero => simpa [fill0] using he [] rfl
  | succ n ih =>
    rw [fill_step,fill_step]
    exact avg_le fun a => ih _ fun u hu => by simpa using he (a::u) (by simp [hu])

theorem fill_const (n : ℕ) (w : Word) (x : ℝ) : fill n (fun _ => x) w = x := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [fill_step,ih,avg_const]

theorem fill_mul (n : ℕ) (f : Val) (x : ℝ) (w : Word) :
    fill n (fun u => x * f u) w = x * fill n f w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [fill_step,ih,avg_const_mul]

theorem fill_prefix (n : ℕ) (f : Val) (v w : Word) :
    fill n (fun u => f (v++u)) w = fill n f (v++w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [fill_step,ih,List.append_assoc]

/-- Project a table on words of length r to any shorter prefix. -/
def meanAt (r : ℕ) (f : Val) (w : Word) := fill (r-w.length) f w

theorem meanAt_self {r : ℕ} (f : Val) {w : Word} (h : w.length = r) :
    meanAt r f w = f w := by rw [meanAt,h,Nat.sub_self,fill0]

theorem meanAt_step {r : ℕ} (f : Val) {w : Word} (h : w.length < r) :
    meanAt r f w = avg fun a => meanAt r f (w++[a]) := by
  simp only [meanAt,List.length_append,List.length_singleton]
  rw [show r-w.length = r-(w.length+1)+1 by omega,fill_step]

theorem meanAt_tower {r : ℕ} (f : Val) {w : Word} (h : w.length ≤ r) :
    meanAt (r+1) f w = meanAt r (fun v => avg fun a => f (v++[a])) w := by
  have hf (n : ℕ) (u : Word) :
      fill (n+1) f u = fill n (fun v => avg fun a => f (v++[a])) u := by
    induction n generalizing u with
    | zero => rfl
    | succ n ih => rw [fill_step,fill_step]; exact avg_congr fun _ => ih _
  rw [meanAt,meanAt,Nat.succ_sub h,hf]

theorem meanAt_le {r : ℕ} {f h : Val} (he : ∀ w : Word, w.length = r → f w ≤ h w)
    {w : Word} (hw : w.length ≤ r) : meanAt r f w ≤ meanAt r h w :=
  fill_le _ _ _ _ fun u hu => he _ (by rw [List.length_append,hu]; omega)

theorem meanAt_mul (r : ℕ) (f : Val) (x : ℝ) (w : Word) :
    meanAt r (fun u => x * f u) w = x * meanAt r f w := fill_mul _ _ _ _

theorem meanAt_const (r : ℕ) (x : ℝ) (w : Word) :
    meanAt r (fun _ => x) w = x := fill_const _ _ _

end Mott.Walk
