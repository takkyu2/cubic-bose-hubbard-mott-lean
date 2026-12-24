module

public import Mott.Residue

/-! A nonnegative sum over chronological words, preserving both bond labels at side two. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

abbrev Edge (L : ℕ) := Axis × Bool × Site L

def src (e : Edge L) : Site L := if e.2.1 then e.2.2 else e.2.2 + step L e.1
def dst (e : Edge L) : Site L := if e.2.1 then e.2.2 + step L e.1 else e.2.2

theorem src_ne_dst (e : Edge L) : src e ≠ dst e := by
  unfold src dst
  split <;> simp [step_ne_zero]

theorem transfers_eq (L N : ℕ) :
    transfers L N = ∑ e : Edge L, hop N (src e) (dst e) := by
  rw [transfers,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,src,dst,Bool.false_eq_true,
    ite_true,ite_false,dia,forward,transpose_sum,hop_transpose]

def occupied (m : Fock L N) (e : Edge L) : Fock L N :=
  if h : ∃ n : Fock L N, hop N (src e) (dst e) m n ≠ 0 then h.choose else m

theorem hop_deterministic {m a b : Fock L N} {x y : Site L}
    (ha : hop N x y m a ≠ 0) (hb : hop N x y m b ≠ 0) : a = b := by
  have hx : occ m x ≠ 0 := fun h => ha (hop_empty _ _ _ h _)
  cases N with
  | zero => have := occ_bound m x; omega
  | succ N =>
    obtain ⟨k,rfl⟩ := occ_extract x hx
    rw [show a = y ::ₛ k from of_not_not fun h => ha (ladder_other _ _ _ _ h)]
    exact (of_not_not fun h => hb (ladder_other _ _ _ _ h)).symm

def coeff (m : Fock L N) (e : Edge L) := hop N (src e) (dst e) m (occupied m e)

theorem hop_only {m a : Fock L N} {e : Edge L} (h : hop N (src e) (dst e) m a ≠ 0) :
    occupied m e = a := by
  have he : ∃ n : Fock L N, hop N (src e) (dst e) m n ≠ 0 := ⟨a,h⟩
  rw [occupied,dite_eq_left he]
  exact hop_deterministic he.choose_spec h

theorem coeff_nn (m : Fock L N) (e : Edge L) : 0 ≤ coeff m e := hop_nonneg _ _ _ _

theorem hop_sum (m : Fock L N) (f : Fock L N → ℝ) :
    (∑ n, transfers L N m n * f n) = ∑ e : Edge L, coeff m e * f (occupied m e) := by
  simp only [transfers_eq,Matrix.sum_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_eq_single (occupied m e)]
  · rfl
  intro n h
  rw [show hop N (src e) (dst e) m n = 0 from of_not_not fun hn =>
    h (hop_only hn).symm,zero_mul]

/-- Read a chronological sequence of labeled hops from the row configuration
to the column configuration. The transpose convention is harmless since the sum is symmetric. -/
def history (g b ε : ℝ) (k : Fock L N) : List (Edge L) → Fock L N → ℝ :=
  List.rec (motive := fun _ => Fock L N → ℝ)
    (fun m => (1 : Op L N) m k / denom g b ε m)
    (fun a _ v m => (coeff m a * v (occupied m a)) / denom g b ε m)

theorem hist_nil (g b ε : ℝ) (k m : Fock L N) :
    history g b ε k [] m = (1 : Op L N) m k / denom g b ε m := rfl

theorem hist_cons (g b ε : ℝ) (k m : Fock L N) (a : Edge L) (w : List (Edge L)) :
    history g b ε k (a::w) m = (coeff m a * history g b ε k w (occupied m a)) / denom g b ε m :=
  rfl

def layer (g b ε : ℝ) (m k : Fock L N) (j : ℕ) :=
  ∑ w : Fin j → Edge L, history g b ε k (List.ofFn w) m

theorem layer_zero (g b ε : ℝ) (m k : Fock L N) :
    layer g b ε m k 0 = (1 : Op L N) m k / denom g b ε m := by
  simp [layer,hist_nil]

theorem layer_succ (g b ε : ℝ) (m k : Fock L N) (j : ℕ) :
    layer g b ε m k (j+1) =
      (∑ a : Edge L, coeff m a * layer g b ε (occupied m a) k j) / denom g b ε m := by
  rw [layer,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+1) => Edge L)),
    Fintype.sum_prod_type,sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [layer,mul_sum,sum_div]
  refine sum_congr rfl fun w _ => ?_
  change history _ _ _ k (List.ofFn (Fin.cons a w)) m = _
  simp [List.ofFn_succ,hist_cons]

theorem partial_layers (g b ε : ℝ) (m k : Fock L N) (j : ℕ) :
    partialGreen L N g b ε j m k = ∑ i ∈ range j, layer g b ε m k i := by
  induction j generalizing m with
  | zero => simp [pg_zero]
  | succ j ih =>
    rw [pg_succ,transferStep,of_apply,hop_sum,sum_range_succ',layer_zero]
    simp only [layer_succ,ih,mul_sum,← sum_div]
    rw [sum_comm (s := univ) (t := range j)]
    rw [add_div,add_comm]

theorem history_nn {g b ε : ℝ} (hb : b ≤ E L N g) (hε : 0 < ε) (m k : Fock L N)
    (w : List (Edge L)) : 0 ≤ history g b ε k w m := by
  induction w generalizing m with
  | nil =>
    rw [hist_nil,Matrix.one_apply]
    apply div_nonneg _ (denom_pos hb hε _).le
    split <;> norm_num
  | cons a w ih => exact div_nonneg (mul_nonneg (coeff_nn _ _) (ih _)) (denom_pos hb hε _).le

theorem history_series {g b ε : ℝ} (hb : b ≤ E L N g) (hε : 0 < ε) (m k : Fock L N) :
    HasSum (layer g b ε m k) (resolvent L N g b ε m k) := by
  have h (i : ℕ) : 0 ≤ layer g b ε m k i := sum_nonneg fun _ _ => history_nn hb hε _ _ _
  rw [hasSum_iff_tendsto_nat_of_nonneg h]
  simpa only [partial_layers] using partial_limit hb hε m k

theorem coeff_occ {m : Fock L N} {e : Edge L} (h : coeff m e ≠ 0) (x : Site L) :
    occ m x + (if x = dst e then 1 else 0) =
    occ (occupied m e) x + (if x = src e then 1 else 0) := hop_occ h

theorem coeff_value (m : Fock L N) (e : Edge L) :
    coeff m e = Real.sqrt (occ m (src e) * (occ m (dst e) + (1:ℝ))) := by
  let x := src e
  let y := dst e
  by_cases hx : occ m x = 0
  · rw [coeff,hop_empty _ _ _ hx,show occ m (src e) = 0 from hx,Nat.cast_zero,
      zero_mul,Real.sqrt_zero]
  cases N with
  | zero => have := occ_bound m x; omega
  | succ N =>
    obtain ⟨k,rfl⟩ := occ_extract x hx
    have hh : hop (N+1) x y (x ::ₛ k) (y ::ₛ k) ≠ 0 := by
      rw [ladder_entry]
      positivity
    have hy : dst e ≠ x := (src_ne_dst _).symm
    rw [coeff,hop_only (e := e) hh]
    change hop _ x y (x ::ₛ k) (y ::ₛ k) = Real.sqrt (↑(occ (x ::ₛ k) x) *
      (↑(occ (x ::ₛ k) (dst e)) + (1:ℝ)))
    rw [ladder_entry,occ_cons_nat,occ_cons_nat,ite_eq_right hy]
    simp [y]

end Mott
