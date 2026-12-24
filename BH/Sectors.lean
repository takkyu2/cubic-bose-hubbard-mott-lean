module

public import BH.KineticControl

/-!
# Insertion, sector differences and spatially localized trials
-/

@[expose] public section
noncomputable section

/-!
## The shifted Hamiltonian in a site potential and general one-body variations
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

abbrev Landscape (L : ℕ) := Site L → ℝ

def countW (w : Landscape L) (m : Fock L N) := ∑ x, w x * occ m x

def extH (N : ℕ) (g : ℝ) (w : Landscape L) : Op L N :=
  H L N g + diagonal (fun m => 6*N + countW w m)

theorem ext_symm (N : ℕ) (g : ℝ) (w : Landscape L) :
    (extH N g w)ᵀ = extH N g w := by
  rw [extH, transpose_add,H_symm,diagonal_transpose]

theorem count_labels (w : Landscape L) (X : Labels L N) :
    countW w (pack X) = ∑ i, w (X i) := pop_sum X w

theorem B_nonneg (X : Labels L N) (m : Fock L N) : 0 ≤ B L N X m := by
  rw [B, of_apply]
  split <;> positivity

theorem hop_nonneg (x y : Site L) (m n : Fock L N) : 0 ≤ hop N x y m n := by
  rw [hop, Matrix.mul_apply]
  refine sum_nonneg fun X _ => mul_nonneg ?_ (B_nonneg _ _)
  rw [Matrix.mul_apply]
  refine sum_nonneg fun Y _ => mul_nonneg (B_nonneg _ _) ?_
  rw [Matrix.sum_apply]
  refine sum_nonneg fun i _ => ?_
  rw [Matrix.of_apply]
  split <;> norm_num

theorem forward_nonneg (j : Axis) (m n : Fock L N) :
    0 ≤ forward L N j m n := by
  rw [forward, Matrix.sum_apply]
  exact sum_nonneg fun _ _ => hop_nonneg _ _ _ _

theorem ext_off (g : ℝ) (w : Landscape L) (m n : Fock L N) (h : m ≠ n) :
    extH N g w m n ≤ 0 := by
  rw [extH, H, Matrix.add_apply, Matrix.sub_apply, diagonal_apply_ne _ h,diagonal_apply_ne _ h,
    add_zero,sub_nonpos, Matrix.sum_apply]
  refine sum_nonneg fun j _ => ?_
  rw [dia, Matrix.add_apply, transpose_apply]
  exact add_nonneg (forward_nonneg _ _ _) (forward_nonneg _ _ _)

def halfCol (g β : ℝ) (w : Landscape L) (m : Fock L N) : Field L N :=
  B L N *ᵥ (thermal (extH N g w) (β/2)).col m

theorem halfCol_nonneg (g : ℝ) {β : ℝ} (hβ : 0 ≤ β) (w : Landscape L)
    (m : Fock L N) (X : Labels L N) : 0 ≤ halfCol g β w m X := by
  rw [halfCol, B_mulVec]
  exact div_nonneg (thermal_nonneg (ext_off g w) (by positivity) _ _) (Real.sqrt_nonneg _)

theorem halfCol_perm (g β : ℝ) (w : Landscape L) (m : Fock L N)
    (σ : Equiv.Perm (Fin N)) (X : Labels L N) :
    halfCol g β w m (X ∘ σ) = halfCol g β w m X := by
  rw [halfCol, B_mulVec, B_mulVec, pack_perm]

/-- Compatibility of a labelled operator and its bosonic restriction. -/
def Acts (R : Raw L N) (A : Op L N) : Prop := R * B L N = B L N * A

theorem acts_iff (R : Raw L N) (A : Op L N) :
    Acts R A ↔ ∀ v, R *ᵥ B L N *ᵥ v = B L N *ᵥ A *ᵥ v := by
  simp only [Acts, mulVec_mulVec]
  exact ⟨fun h v => congrArg (fun M => M *ᵥ v) h,
    fun h => Matrix.mulVec_injective (funext h)⟩

theorem Acts.product {R S : Raw L N} {A D : Op L N} (h : Acts R A) (k : Acts S D) :
    Acts (R*S) (A*D) := by
  unfold Acts at *
  rw [Matrix.mul_assoc, k, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

theorem Acts.comm {R S : Raw L N} {A D : Op L N} (h : Acts R A) (k : Acts S D) :
    Acts (ad R S) (ad A D) := by
  have h1 := h.product k
  have h2 := k.product h
  unfold Acts at *
  rw [ad,ad,Matrix.sub_mul,Matrix.mul_sub,h1,h2]

def stamped (R : Raw L N) := (B L N)ᵀ * R * B L N

theorem Acts.stamp {R : Raw L N} {A : Op L N} (h : Acts R A) : stamped R = A := by
  unfold Acts at h
  rw [stamped,Matrix.mul_assoc,h,← Matrix.mul_assoc,B_isometry,one_mul]

theorem stamp_transpose (R : Raw L N) : (stamped R)ᵀ = stamped Rᵀ := by
  rw [stamped,transpose_mul,transpose_mul,transpose_transpose,stamped,Matrix.mul_assoc]

theorem Acts.pair {R : Raw L N} {A : Op L N} (h : Acts R A) (v : Fock L N → ℝ) :
    (B L N *ᵥ v) ⬝ᵥ R *ᵥ B L N *ᵥ v = v ⬝ᵥ A *ᵥ v := by
  rw [(acts_iff _ _).mp h,B_pair]

theorem Acts.half {R : Raw L N} {A : Op L N} (h : Acts R A)
    (g β : ℝ) (w : Landscape L) :
    ∑ m, halfCol g β w m ⬝ᵥ R *ᵥ halfCol g β w m = (thermal (extH N g w) β * A).trace := by
  let M := thermal (extH N g w) (β/2)
  have he : M * M = thermal (extH N g w) β := by
    unfold M
    rw [← thermal_add (ext_symm _ _ _), add_halves]
  simp only [halfCol,h.pair]
  change (Mᵀ * (A * M)).trace = _
  have hs : Mᵀ = M := thermal_symm (ext_symm _ _ _) _
  rw [hs, ← Matrix.mul_assoc, trace_mul_cycle, he]

theorem halfCol_mass (N : ℕ) (g β : ℝ) (w : Landscape L) :
    ∑ m : Fock L N, mass (halfCol g β w m) = total (extH N g w) β := by
  have he : Acts (1 : Raw L N) 1 := by rw [Acts,Matrix.one_mul,Matrix.mul_one]
  simpa only [mass,sq,dotProduct,one_mulVec,mul_one,total] using he.half g β w

def tier (N : ℕ) (A : Orb L) := ∑ i : Fin N, slot i A

theorem slot_transpose (i : Fin N) (A : Orb L) : (slot i A)ᵀ = slot i Aᵀ := by
  rw [slot,tens_transpose,slot]
  congr 1
  funext k
  by_cases h : k = i <;> simp [h]

theorem tier_transpose (N : ℕ) (A : Orb L) : (tier N A)ᵀ = tier N Aᵀ := by
  simp only [tier,transpose_sum,slot_transpose]

theorem tier_vec (A : Orb L) (f : Field L N) (X : Labels L N) :
    (tier N A *ᵥ f) X = ∑ i, ∑ x, A (X i) x * f (Function.update X i x) := by
  simp only [tier, sum_mulVec, Finset.sum_apply, slot_apply]

theorem tier_perm (A : Orb L) (v : Fock L N → ℝ)
    (σ : Equiv.Perm (Fin N)) (X : Labels L N) :
    (tier N A *ᵥ B L N *ᵥ v) (X ∘ σ) = (tier N A *ᵥ B L N *ᵥ v) X := by
  rw [tier_vec,tier_vec]
  refine Fintype.sum_equiv σ _ _ fun i => sum_congr rfl fun x _ => ?_
  have he : Function.update (X ∘ σ) i x = Function.update X (σ i) x ∘ σ := by
    funext k
    by_cases h : k = i
    · simp [h]
    simp [h]
  rw [he,B_mulVec,B_mulVec,pack_perm]
  rfl

theorem tier_acts (N : ℕ) (A : Orb L) : Acts (tier N A) (stamped (tier N A)) := by
  rw [acts_iff]
  intro v
  rw [stamped,← mulVec_mulVec, ← mulVec_mulVec,projection_fixes (tier_perm A v)]

theorem slot_ad (i : Fin N) (A D : Orb L) : ad (slot i A) (slot i D) = slot i (ad A D) := by
  have h (U V : Orb L) : slot i U * slot i V = slot i (U * V) := by
    rw [slot, slot, tens_mul,slot]
    congr 1
    funext k
    by_cases hk : k = i <;> simp [hk]
  rw [ad,h,h,ad]
  apply Matrix.mulVec_injective
  funext f X
  simp only [sub_mulVec,Pi.sub_apply,slot_apply,Matrix.sub_apply,sub_mul,sum_sub_distrib]

theorem slot_commute {i k : Fin N} (h : i ≠ k) (A D : Orb L) :
    slot i A * slot k D = slot k D * slot i A := by
  rw [slot,slot,tens_mul,tens_mul]
  congr 1
  funext u
  by_cases hu : u = i
  · simp [hu,h]
  simp [hu]

theorem tier_ad (N : ℕ) (A D : Orb L) : ad (tier N A) (tier N D) = tier N (ad A D) := by
  rw [ad,tier,tier,tier,sum_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,sum_mul,← sum_sub_distrib,Fintype.sum_eq_single i]
  · exact slot_ad i A D
  intro k hk
  exact sub_eq_zero.mpr (slot_commute hk.symm A D)

def neighbors (L : ℕ) : Orb L := Matrix.of fun x y => ∑ j : Axis,
  ((if x+step L j = y then 1 else 0) + (if x-step L j = y then 1 else 0) : ℝ)

theorem neighbors_apply (x : Site L) (f : Landscape L) :
    ∑ y, neighbors L x y * f y = ∑ j, (f (x+step L j) + f (x-step L j)) := by
  simp only [neighbors, of_apply, sum_mul]
  rw [sum_comm]
  simp [add_mul,ite_mul,sum_add_distrib]

theorem neighbors_symm (x y : Site L) : neighbors L x y = neighbors L y x := by
  rw [neighbors,of_apply,of_apply]
  refine sum_congr rfl fun j _ => ?_
  simp only [sub_eq_iff_eq_add]
  simp only [eq_comm, add_comm]

theorem reflect_neighbors (a x y : Site L) :
    neighbors L (a-x) (a-y) = neighbors L x y := by
  rw [neighbors,of_apply,of_apply]
  refine sum_congr rfl fun j _ => ?_
  simp only [show a-x+step L j = a-(x-step L j) by abel,
    show a-x-step L j = a-(x+step L j) by abel, sub_right_inj, add_comm]

theorem neighbors_nonneg (x y : Site L) : 0 ≤ neighbors L x y := by
  rw [neighbors,of_apply]
  refine sum_nonneg fun j _ => add_nonneg ?_ ?_ <;> split <;> simp

theorem jump_tier (f : Field L N) (X : Labels L N) :
    (tier N (neighbors L) *ᵥ f) X = ∑ j, jump X j f := by
  rw [tier_vec]
  simp_rw [neighbors_apply]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [update_add, sub_eq_add_neg, update_add]
  simp only [delta,sub_eq_add_neg, Pi.single_neg]

def onsite (g : ℝ) (w : Landscape L) (X : Labels L N) :=
  g * pairs (pack X) + (6*N + ∑ i, w (X i))

def externalRaw (N : ℕ) (g : ℝ) (w : Landscape L) : Raw L N :=
  diagonal (onsite g w) - tier N (neighbors L)

theorem external_acts (N : ℕ) (g : ℝ) (w : Landscape L) :
    Acts (externalRaw N g w) (extH N g w) := by
  rw [acts_iff]
  intro v
  funext X
  rw [extH,externalRaw,sub_mulVec,add_mulVec,mulVec_add,Pi.add_apply,Pi.sub_apply,
    B_H, B_diag, mulVec_diagonal, jump_tier, onsite,count_labels]
  unfold jump
  ring

theorem ext_variation (N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 < β) (w : Landscape L) (A : Orb L) :
    0 ≤ ∑ m : Fock L N, halfCol g β w m ⬝ᵥ
      ad (tier N Aᵀ) (ad (externalRaw N g w) (tier N A)) *ᵥ halfCol g β w m := by
  rw [((tier_acts N Aᵀ).comm ((external_acts N g w).comm (tier_acts N A))).half,
    ← tier_transpose, ← stamp_transpose]
  have he := double_ad (ext_symm N g w) (stamped (tier N A)) hβ
  rw [Gibbs, Matrix.smul_mul,trace_smul,smul_eq_mul] at he
  exact nonneg_of_mul_nonneg_right he (inv_pos.mpr (total_pos (ext_symm N g w) _))

end BH

end

/-!
## Heat evolution on real symmetric matrices and the lattice transition kernel
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

variable {ι κ α : Type}

theorem MatrixDeriv.product [Fintype κ] {A : ℝ → Matrix ι κ ℝ} {D : ℝ → Matrix κ α ℝ}
    {A' : Matrix ι κ ℝ} {D' : Matrix κ α ℝ} {t : ℝ}
    (h : MatrixDeriv A A' t) (k : MatrixDeriv D D' t) :
    MatrixDeriv (fun s => A s * D s) (A' * D t + A t * D') t := by
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply,← sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ => (h i l).mul (k l j)

theorem MatrixDeriv.reverse {A : ℝ → Matrix ι κ ℝ} {A' : Matrix ι κ ℝ} {r t : ℝ}
    (h : MatrixDeriv A A' (r-t)) :
    MatrixDeriv (fun s => A (r-s)) (-A') t := fun i j => (h i j).comp_const_sub r t

theorem MatrixDeriv.scale {A : ℝ → Matrix ι κ ℝ} {A' : Matrix ι κ ℝ} {t : ℝ}
    {c : ℝ → ℝ} {d : ℝ} (h : MatrixDeriv A A' t) (k : HasDerivAt c d t) :
    MatrixDeriv (fun s => c s • A s) (d • A t + c t • A') t :=
  fun i j => k.mul (h i j)

variable [Fintype ι] [DecidableEq ι]

theorem evolution_zero (A : SqR ι) : thermal A 0 = 1 := by simp [thermal]

theorem thermal_left {A : SqR ι} (hA : Aᵀ = A) (s : ℝ) :
    MatrixDeriv (thermal A) (-(A * thermal A s)) s := by
  obtain ⟨U,E,hu,ha⟩ := split_real hA
  let D := fun s => diagonal fun i => weight (E i) s
  have hd : MatrixDeriv D (-(diagonal E * D s)) s := by
    intro i k
    by_cases e : i = k
    · subst k
      simpa only [D, Matrix.neg_apply, diagonal_mul, diagonal_apply_eq] using weight_deriv (E i) s
    · simpa only [D, Matrix.neg_apply, diagonal_mul, diagonal_apply_ne _ e, mul_zero, neg_zero]
        using (hasDerivAt_const s (0:ℝ))
  have hh := (hd.left U).right Uᵀ
  rw [show thermal A = (fun t => U * D t * Uᵀ) from funext (thermal_form hu ha), ha]
  simp only [mul_neg,neg_mul,Matrix.mul_assoc] at hh ⊢
  rw [← Matrix.mul_assoc Uᵀ,hu,one_mul]
  exact hh

theorem thermal_comm {A : SqR ι} (hA : Aᵀ = A) (s : ℝ) :
    A * thermal A s = thermal A s * A := by
  obtain ⟨U,E,hu,ha⟩ := split_real hA
  rw [thermal_form hu ha,ha]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ,hu,one_mul]
  rw [← Matrix.mul_assoc Uᵀ,hu,one_mul]
  simp only [← Matrix.mul_assoc (diagonal _),diagonal_mul_diagonal,mul_comm]

theorem thermal_right {A : SqR ι} (hA : Aᵀ = A) (s : ℝ) :
    MatrixDeriv (thermal A) (-(thermal A s * A)) s := by
  rw [← thermal_comm hA]
  exact thermal_left hA s

variable [Fintype κ] [DecidableEq κ]

theorem evolution_intertwine {A : SqR ι} {D : SqR κ} (hA : Aᵀ = A) (hD : Dᵀ = D)
    (C : Matrix ι κ ℝ) (hc : A * C = C * D) (s : ℝ) :
    thermal A s * C = C * thermal D s := by
  let F (t : ℝ) := thermal A (s-t) * (C * thermal D t)
  have hh (t : ℝ) : MatrixDeriv F 0 t := by
    have hd := (MatrixDeriv.reverse (r := s) (t := t) (thermal_right hA (s-t))).product
      ((thermal_left hD t).left C)
    simp only [neg_neg,Matrix.mul_neg,Matrix.mul_assoc,← Matrix.mul_assoc A C,hc] at hd
    simpa only [Matrix.mul_assoc,add_neg_cancel] using hd
  have he : F 0 = F s := by
    ext i j
    exact is_const_of_deriv_eq_zero (fun t => (hh t i j).differentiableAt)
      (fun t => (hh t i j).deriv) _ _
  simpa only [F,sub_zero,sub_self,evolution_zero,Matrix.mul_one,Matrix.one_mul] using he

theorem evolution_fixed {A : SqR ι} (hA : Aᵀ = A) (v : ι → ℝ) (hv : A *ᵥ v = 0) (s : ℝ) :
    thermal A s *ᵥ v = v := by
  let C : Matrix ι Unit ℝ := Matrix.of fun i _ => v i
  have he : A * C = C * (0 : SqR Unit) := by
    rw [Matrix.mul_zero]
    ext i j
    exact congrFun hv i
  have hh := evolution_intertwine hA (transpose_zero (m := Unit) (n := Unit) (α := ℝ)) C he s
  rw [show thermal (0 : SqR Unit) s = 1 by simp [thermal], Matrix.mul_one] at hh
  exact funext fun i => congrFun (congrFun hh i) ()

omit [Fintype κ] [DecidableEq κ] in
theorem evolution_positive {A : SqR ι} [Nonempty ι] (h : ∀ i j, i ≠ j → A i j ≤ 0)
    {s : ℝ} (hs : 0 ≤ s) {C : Matrix ι κ ℝ} (hc : ∀ i j, 0 ≤ C i j) (i : ι) (j : κ) :
    0 ≤ (thermal A s * C) i j :=
  sum_nonneg fun k _ => mul_nonneg (thermal_nonneg h hs i k) (hc k j)

def lap (L : ℕ) : Orb L := (6:ℝ) • 1 - neighbors L

theorem lap_symm (L : ℕ) : (lap L)ᵀ = lap L := by
  rw [lap,transpose_sub,transpose_smul,transpose_one]
  congr 1
  ext i j
  exact neighbors_symm _ _

theorem lap_vec (f : Landscape L) (x : Site L) :
    (lap L *ᵥ f) x = 6*f x - ∑ j, (f (x+step L j) + f (x-step L j)) := by
  rw [lap,sub_mulVec,smul_mulVec,one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    ← neighbors_apply]
  rfl

theorem lap_zero (L : ℕ) : lap L *ᵥ (fun _ => 1) = 0 := by
  ext x
  rw [lap_vec]
  norm_num [Axis]

def walk (L : ℕ) (t : ℝ) := thermal (lap L) t

theorem walk_zero (L : ℕ) : walk L 0 = 1 := evolution_zero _

theorem walk_add (L : ℕ) (t s : ℝ) : walk L (t+s) = walk L t * walk L s :=
  thermal_add (lap_symm _) _ _

theorem walk_nonneg {t : ℝ} (ht : 0 ≤ t) (x y : Site L) : 0 ≤ walk L t x y := by
  apply thermal_nonneg _ ht
  intro i k hik
  rw [lap,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_ne hik,smul_zero]
  exact sub_nonpos.mpr (neighbors_nonneg _ _)

theorem walk_symm (t : ℝ) (x y : Site L) : walk L t x y = walk L t y x :=
  congrFun (congrFun (thermal_symm (lap_symm L) t) y) x

theorem walk_row (t : ℝ) (x : Site L) : ∑ y, walk L t x y = 1 := by
  have hh := congrFun (evolution_fixed (lap_symm L) _ (lap_zero L) t) x
  simpa only [walk,mulVec,dotProduct,mul_one] using hh

theorem walk_col (t : ℝ) (y : Site L) : ∑ x, walk L t x y = 1 := by
  simpa only [walk_symm t y] using walk_row t y

theorem walk_deriv (L : ℕ) (t : ℝ) :
    MatrixDeriv (walk L) (-(walk L t * lap L)) t := thermal_right (lap_symm L) t

theorem walk_shift (t : ℝ) (x y a : Site L) :
    walk L t (x+a) (y+a) = walk L t x y := by
  let C : Orb L := Matrix.of fun i j => if i+a = j then 1 else 0
  have hu (A : Orb L) (x y : Site L) : (C * A) x y = A (x+a) y := by
    simp [C,Matrix.mul_apply]
  have hv (A : Orb L) (x y : Site L) : (A * C) x (y+a) = A x y := by
    simp [C,Matrix.mul_apply]
  have hc : lap L * C = C * lap L := by
    ext i j
    obtain ⟨z,rfl⟩ := (Equiv.addRight a).surjective j
    change _ = (C * lap L) i (z+a)
    rw [hu,show (Equiv.addRight a) z = z+a from rfl,hv]
    simp only [lap,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,add_left_inj]
    rw [← reflect_neighbors a (i+a) (z+a)]
    simp only [show a-(i+a) = 0-i by abel, show a-(z+a) = 0-z by abel, reflect_neighbors]
  rw [← hu (walk L t) x (y+a),walk,evolution_intertwine (lap_symm _) (lap_symm _) C hc t |>.symm,hv]

def diffuse (t : ℝ) (f : Landscape L) := walk L t *ᵥ f

theorem diffuse_shift (t : ℝ) (f : Landscape L) (x a : Site L) :
    diffuse t f (x+a) = diffuse t (fun y => f (y+a)) x := by
  unfold diffuse mulVec dotProduct
  rw [← Equiv.sum_comp (Equiv.addRight a)]
  exact sum_congr rfl fun y _ => by simp only [Equiv.coe_addRight,walk_shift]

theorem diffuse_deriv (t : ℝ) (f : Landscape L) (x : Site L) :
    HasDerivAt (fun s => diffuse s f x) (-diffuse t (lap L *ᵥ f) x) t := by
  have hh := (walk_deriv L t).right (Matrix.of (fun i (_ : Unit) => f i))
  rw [diffuse,mulVec_mulVec]
  rw [Matrix.neg_mul] at hh
  exact hh x ()

theorem diffuse_add (t s : ℝ) (f : Landscape L) :
    diffuse (t+s) f = diffuse t (diffuse s f) := by
  rw [diffuse,diffuse,diffuse,walk_add,mulVec_mulVec]

theorem diffuse_const (t c : ℝ) (x : Site L) : diffuse t (fun _ => c) x = c := by
  simp only [diffuse,mulVec,dotProduct,← sum_mul,walk_row,one_mul]

theorem diffuse_mono {t : ℝ} (ht : 0 ≤ t) {f g : Landscape L} (h : ∀ x, f x ≤ g x)
    (x : Site L) : diffuse t f x ≤ diffuse t g x :=
  sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (walk_nonneg ht x y)

end BH

end

/-!
## Mixed differences of the repulsive interaction under local reflections
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

/-- Weighted reversal about a variable center. No choice of a half-lattice is needed. -/
def reflectOp (a : Site L) (p : Landscape L) : Orb L :=
  Matrix.of fun x y => if a-x = y then p x else 0

def flipAt (a : Site L) (i : Fin N) (X : Labels L N) :=
  Function.update X i (a-X i)

theorem flip_same (a : Site L) (i : Fin N) (X : Labels L N) :
    flipAt a i X i = a-X i := Function.update_self _ _ _

theorem flip_other (a : Site L) {i k : Fin N} (h : k ≠ i) (X : Labels L N) :
    flipAt a i X k = X k := Function.update_of_ne h _ _

theorem flip_twice (a : Site L) (i : Fin N) (X : Labels L N) :
    flipAt a i (flipAt a i X) = X := by
  simp [flipAt]

theorem flip_comm (a : Site L) {i k : Fin N} (h : i ≠ k) (X : Labels L N) :
    flipAt a k (flipAt a i X) = flipAt a i (flipAt a k X) := by
  simp only [flipAt, Function.update_of_ne h, Function.update_of_ne h.symm]
  exact Function.update_comm h _ _ _

theorem flip_exchange (a : Site L) {i k : Fin N} (h : i ≠ k) (X : Labels L N)
    (he : a-X i = X k) : flipAt a k (flipAt a i X) = X ∘ Equiv.swap i k := by
  funext u
  have he' : a-X k = X i := by rw [← he,sub_sub_cancel]
  by_cases hi : u = i
  · simpa [hi,flip_other _ h,flip_same] using he
  by_cases hk : u = k
  · simpa [hk,flip_other _ h.symm,flip_same] using he'
  simp [flip_other _ hk,flip_other _ hi,Equiv.swap_apply_of_ne_of_ne hi hk]

theorem reflect_transpose (a : Site L) (p : Landscape L) :
    (reflectOp a p)ᵀ = reflectOp a (fun x => p (a-x)) := by
  ext x y
  rw [transpose_apply,reflectOp,reflectOp,of_apply,of_apply]
  have he : a-y=x ↔ a-x=y := by rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add,add_comm]
  simp only [he]
  by_cases h : a-x = y <;> simp [h]

theorem reflect_vec (a : Site L) (p : Landscape L) (f : Field L N)
    (X : Labels L N) : (tier N (reflectOp a p) *ᵥ f) X =
      ∑ i, p (X i) * f (flipAt a i X) := by
  simp [tier_vec,reflectOp,ite_mul,flipAt]

def sameSite (x y : Site L) : ℝ := if x = y then 1 else 0

theorem same_symm (x y : Site L) : sameSite x y = sameSite y x := by
  simp only [sameSite, eq_comm]

theorem same_nonneg (x y : Site L) : 0 ≤ sameSite x y := by
  unfold sameSite
  split <;> simp

def partners (X : Labels L N) (i : Fin N) (z : Site L) :=
  ∑ k, if i = k then 0 else sameSite z (X k)

theorem partners_nonneg (X : Labels L N) (i : Fin N) (z : Site L) :
    0 ≤ partners X i z := by
  refine sum_nonneg fun _ _ => ?_
  split
  · exact le_rfl
  exact same_nonneg _ _

theorem partners_sum (X : Labels L N) :
    ∑ i, partners X i (X i) = 2*pairs (pack X) := (pairs_sum X).symm

theorem partners_flip (a : Site L) (X : Labels L N) {i k : Fin N} (h : i ≠ k)
    (z : Site L) :
    partners (flipAt a k X) i z - partners X i z =
      sameSite z (a-X k) - sameSite z (X k) := by
  rw [partners, partners, ← sum_sub_distrib,Fintype.sum_eq_single k]
  · simp only [h, ite_false, flip_same]
  intro u hu
  rw [flip_other a hu,sub_self]

theorem partners_changed (X : Labels L N) (i : Fin N) (z : Site L) :
    partners (Function.update X i z) i z = partners X i z := by
  refine sum_congr rfl fun k _ => ?_
  by_cases h : i = k
  · simp [h]
  rw [Function.update_of_ne (Ne.symm h)]

theorem pairs_change (X : Labels L N) (i : Fin N) (z : Site L) :
    pairs (pack (Function.update X i z)) - pairs (pack X) =
      partners X i z - partners X i (X i) := by
  let Y := Function.update X i z
  let d := fun k => partners Y k (Y k) - partners X k (X k)
  have hh : (∑ k, d k) = 2*pairs (pack Y) - 2*pairs (pack X) := by
    simp only [d,sum_sub_distrib,partners_sum]
  have he (k : Fin N) (hk : k ≠ i) :
      d k = (if i = k then 0 else sameSite z (X k)) -
        (if i = k then 0 else sameSite (X i) (X k)) := by
    simp only [d,Y,Function.update_of_ne hk,partners,← sum_sub_distrib]
    rw [Fintype.sum_eq_single i]
    · simp only [hk,hk.symm,ite_false,Function.update_self]
      rw [same_symm z,same_symm (X i)]
    intro u hu
    rw [Function.update_of_ne hu,sub_self]
  have he' : (∑ k, d k) - d i = partners X i z - partners X i (X i) := by
    rw [partners,partners,← sum_sub_distrib, ← sum_erase_eq_sub (mem_univ i)]
    rw [← sum_erase univ (a := i) (by simp)]
    exact sum_congr rfl fun k hk => he k (mem_erase.mp hk).1
  have hi : d i = partners X i z - partners X i (X i) := by
    simp only [d,Y,Function.update_self,partners_changed]
  change pairs (pack Y) - _ = _
  linarith only [hh,he',hi]

theorem onsite_flip (g : ℝ) (w : Landscape L) (a : Site L)
    (i : Fin N) (X : Labels L N) :
    onsite g w (flipAt a i X) - onsite g w X =
      g * (partners X i (a-X i) - partners X i (X i)) + (w (a-X i) - w (X i)) := by
  have he : (∑ k, w (flipAt a i X k)) - (∑ k, w (X k)) = w (a-X i) - w (X i) := by
    rw [← sum_sub_distrib, Fintype.sum_eq_single i, flip_same]
    intro k hk
    rw [flip_other a hk, sub_self]
  unfold onsite
  have hh : pairs (pack (flipAt a i X)) - pairs (pack X) =
      partners X i (a-X i) - partners X i (X i) := pairs_change X i (a-X i)
  rw [← hh, ← he]
  ring

theorem onsite_mixed (g : ℝ) (w : Landscape L) (a : Site L)
    {i k : Fin N} (h : i ≠ k) (X : Labels L N) :
    onsite g w (flipAt a k X) - onsite g w (flipAt a i (flipAt a k X)) -
    (onsite g w X - onsite g w (flipAt a i X)) =
      2*g*(sameSite (a-X i) (X k) - sameSite (X i) (X k)) := by
  have he := onsite_flip g w a i (flipAt a k X)
  rw [flip_other a h] at he
  have hu := partners_flip a X h (a-X i)
  have hv := partners_flip a X h (X i)
  have e1 : sameSite (a-X i) (a-X k) = sameSite (X i) (X k) := by
    simp only [sameSite,sub_right_inj]
  have e2 : sameSite (X i) (a-X k) = sameSite (a-X i) (X k) := by
    have h' : X i = a-X k ↔ a-X i = X k := by
      rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add, add_comm, eq_comm]
    simp only [sameSite, h']
  rw [e1] at hu
  rw [e2] at hv
  linear_combination -he + onsite_flip g w a i X - g * hu + g * hv

def flipTerm (v : Field L N) (a : Site L) (p : Landscape L)
    (i k : Fin N) (f : Field L N) (X : Labels L N) : ℝ :=
  p (a-X k) * (p (flipAt a k X i) *
    ((v (flipAt a k X) - v (flipAt a i (flipAt a k X))) * f (flipAt a i (flipAt a k X)))) -
  p (X i) * ((v X - v (flipAt a i X)) *
    (p (a-flipAt a i X k) * f (flipAt a k (flipAt a i X))))

theorem first_flip (v : Field L N) (a : Site L) (p : Landscape L)
    (f : Field L N) (X : Labels L N) :
    (ad (diagonal v) (tier N (reflectOp a p)) *ᵥ f) X =
    ∑ i, p (X i) * ((v X - v (flipAt a i X)) * f (flipAt a i X)) := by
  rw [ad,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,Pi.sub_apply,mulVec_diagonal,reflect_vec,
    reflect_vec,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]
  ring

theorem second_flip (v : Field L N) (a : Site L) (p : Landscape L)
    (f : Field L N) (X : Labels L N) :
    (ad (tier N (reflectOp a p)ᵀ) (ad (diagonal v) (tier N (reflectOp a p))) *ᵥ f) X =
      ∑ i, ∑ k, flipTerm v a p i k f X := by
  rw [ad,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,Pi.sub_apply,reflect_transpose,
    reflect_vec,first_flip]
  simp only [first_flip,reflect_vec,mul_sum,flipTerm,sum_sub_distrib]
  rw [sum_comm]

theorem flipTerm_diag (v : Field L N) (a : Site L) (p : Landscape L)
    (i : Fin N) (f : Field L N) (X : Labels L N) :
    flipTerm v a p i i f X =
      (p (X i)^2 + p (a-X i)^2) * (v (flipAt a i X) - v X) * f X := by
  rw [flipTerm,flip_twice,flip_same,sub_sub_cancel]
  ring

theorem flipTerm_other {g : ℝ} (hg : 0 ≤ g) (w : Landscape L) (a : Site L)
    (p : Landscape L) (hp : ∀ x, 0 ≤ p x) {i k : Fin N} (hik : i ≠ k)
    (f : Field L N) (hf : ∀ X, 0 ≤ f X)
    (hs : ∀ σ : Equiv.Perm (Fin N), ∀ Y : Labels L N, f (Y ∘ σ) = f Y)
    (X : Labels L N) :
    flipTerm (onsite g w) a p i k f X ≤
      2*g*p (X i)^2 * sameSite (a-X i) (X k) * f X := by
  have he : flipTerm (onsite g w) a p i k f X =
      2*g*p (X i)*p (a-X k) * (sameSite (a-X i) (X k) - sameSite (X i) (X k)) *
      f (flipAt a k (flipAt a i X)) := by
    rw [flipTerm,flip_other a hik,flip_other a hik.symm,flip_comm a hik]
    linear_combination p (X i)*p (a-X k)*f (flipAt a i (flipAt a k X)) *
      onsite_mixed g w a hik X
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_self _ (same_nonneg _ _))
      (by have := hp (X i); have := hp (a-X k); positivity)) (hf _))
  by_cases h : a-X i = X k
  · rw [flip_exchange a hik X h,hs,show a-X k = X i by rw [← h,sub_sub_cancel]]
    exact le_of_eq (by ring)
  simp [sameSite,h]

theorem onsite_pointwise {g : ℝ} (hg : 0 ≤ g) (w : Landscape L) (a : Site L)
    (p : Landscape L) (hp : ∀ x, 0 ≤ p x) (f : Field L N) (hf : ∀ X, 0 ≤ f X)
    (hs : ∀ σ : Equiv.Perm (Fin N), ∀ Y : Labels L N, f (Y ∘ σ) = f Y)
    (X : Labels L N) :
    (ad (tier N (reflectOp a p)ᵀ) (ad (diagonal (onsite g w)) (tier N (reflectOp a p))) *ᵥ f) X ≤
    ∑ i, ((p (X i)^2 + p (a-X i)^2) * (onsite g w (flipAt a i X) - onsite g w X) * f X +
      2*g*p (X i)^2 * partners X i (a-X i) * f X) := by
  rw [second_flip]
  refine sum_le_sum fun i _ => ?_
  rw [← flipTerm_diag,← add_sum_erase _ (flipTerm _ _ _ i · f X) (mem_univ i)]
  apply add_le_add_right
  rw [partners,mul_sum,sum_mul,← sum_erase univ (a := i) (by simp)]
  refine sum_le_sum fun k hk => ?_
  have hi := (mem_erase.mp hk).1.symm
  rw [ite_eq_right hi]
  exact flipTerm_other hg w a p hp hi f hf hs X

end BH

end

/-!
## Canonical commutation relations and cross-sector energy differences
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem cons_cancel (x : Site L) (m n : Fock L N) : x ::ₛ m = x ::ₛ n ↔ m = n := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  apply Sym.ext
  simpa using congrArg
    (fun s : Fock L (N+1) => (s : Multiset (Site L))) h

theorem occ_cons (x z : Site L) (m : Fock L N) :
    (occ (x ::ₛ m) z : ℝ) = occ m z + sameSite z x := by
  simp only [occ,Sym.coe_cons,Multiset.count_cons,sameSite,Nat.cast_add]
  by_cases h : z = x <;> simp [h]

theorem no_cons (x : Site L) {m : Fock L (N+1)} (h : occ m x = 0) (n : Fock L N) :
    x ::ₛ n ≠ m := by
  rintro rfl
  simp [occ] at h

theorem occ_extract (x : Site L) {m : Fock L (N+1)} (h : occ m x ≠ 0) :
    ∃ n, m = x ::ₛ n :=
  Sym.exists_cons_of_mem (Multiset.count_pos.mp (Nat.pos_of_ne_zero h))

theorem ann_cre_entry (x y : Site L) (m n : Fock L N) :
    (ann N x * (ann N y)ᵀ) m n = if y ::ₛ n = x ::ₛ m then
      Real.sqrt ((occ m x + (1:ℝ)) * (occ n y + (1:ℝ))) else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_eq_single (x ::ₛ m)]
  · simp only [ann,of_apply,transpose_apply,ite_true,mul_ite,mul_zero,Real.sqrt_mul
      (show 0 ≤ (occ m x:ℝ) + 1 by positivity)]
  intro a ha
  simp [ann,Ne.symm ha]

theorem cre_ann (N : ℕ) (x y : Site L) : (ann N x)ᵀ * ann N y = hop (N+1) x y := by
  ext m n
  by_cases h : occ m x = 0
  · rw [Matrix.mul_apply, hop_empty x y m h]
    exact sum_eq_zero fun u _ => by simp [ann,no_cons x h u]
  obtain ⟨s,rfl⟩ := occ_extract x h
  rw [Matrix.mul_apply,Fintype.sum_eq_single s]
  · by_cases hn : n = y ::ₛ s
    · rw [hn,ladder_entry]
      simp [ann,Real.sqrt_mul (show 0 ≤ (occ s x:ℝ) + 1 by positivity)]
    simp [ann,Ne.symm hn,ladder_other x y s n hn]
  intro a ha
  simp [ann,ha]

theorem occ_pos_cons {m : Fock L N} {x : Site L} (h : occ m x ≠ 0) : 0 < N := by
  rw [← occupation_sum m]
  exact (Nat.pos_of_ne_zero h).trans_le (single_le_sum (f := occ m)
    (fun _ _ => Nat.zero_le _) (mem_univ x))

theorem ann_cre_diff (N : ℕ) {x y : Site L} (hxy : x ≠ y) :
    ann N x * (ann N y)ᵀ = hop N y x := by
  ext m n
  rw [ann_cre_entry]
  by_cases h : occ m y = 0
  · have he : y ::ₛ n ≠ x ::ₛ m := by
      intro e
      have he := congrArg (fun s => (occ s y : ℝ)) e
      simp only [occ_cons,sameSite,Ne.symm hxy,h,ite_false,ite_true,Nat.cast_zero] at he
      linarith only [he,Nat.cast_nonneg (α := ℝ) (occ n y)]
    rw [ite_eq_right he, hop_empty y x m h]
  have hn := occ_pos_cons h
  cases N with
  | zero => omega
  | succ N =>
    obtain ⟨s,rfl⟩ := occ_extract _ h
    rw [Sym.cons_swap x y s]
    simp only [cons_cancel]
    by_cases en : n = x ::ₛ s
    · rw [ite_eq_left en,en,ladder_entry]
      simp only [occ_cons,sameSite,hxy,Ne.symm hxy,ite_false,add_zero]
      rw [mul_comm]
    rw [ite_eq_right en,ladder_other y x s n en]

theorem ann_cre (N : ℕ) (x y : Site L) :
    ann N x * (ann N y)ᵀ = hop N y x + sameSite x y • 1 := by
  by_cases h : x = y
  · subst y
    ext m n
    rw [ann_cre_entry, number,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    by_cases hm : m = n
    · rw [hm]
      simp [sameSite, ← sq, Real.sqrt_sq (by positivity : 0 ≤ (occ n x:ℝ) + 1)]
    simp [hm, Ne.symm hm]
  simp [ann_cre_diff _ h,sameSite,h]

theorem ann_ann (N : ℕ) (x y : Site L) :
    ann N x * ann (N+1) y = ann N y * ann (N+1) x := by
  by_cases h : x = y
  · rw [h]
  ext m n
  rw [Matrix.mul_apply, Matrix.mul_apply,Fintype.sum_eq_single (x ::ₛ m),
    Fintype.sum_eq_single (y ::ₛ m)]
  · simp only [ann,of_apply,ite_true,occ_cons,sameSite,h,Ne.symm h,ite_false,add_zero,
      Sym.cons_swap x y m]
    rw [mul_ite,mul_ite,mul_comm (Real.sqrt _),mul_zero,mul_zero]
  · intro a ha
    simp [ann, Ne.symm ha]
  intro a ha
  simp [ann, Ne.symm ha]

theorem hop_zero (x y : Site L) : hop 0 x y = 0 := by simp [hop]

theorem ann_hop (N : ℕ) (x y z : Site L) :
    ann N z * hop (N+1) x y =
      hop N x y * ann N z + sameSite z x • ann N y := by
  rw [← cre_ann,← Matrix.mul_assoc,ann_cre,Matrix.add_mul,Matrix.smul_mul, Matrix.one_mul]
  refine congrArg (· + sameSite z x • ann N y) ?_
  cases N with
  | zero => rw [hop_zero,hop_zero,Matrix.zero_mul,Matrix.zero_mul]
  | succ N =>
    rw [← cre_ann,← cre_ann,Matrix.mul_assoc,Matrix.mul_assoc,ann_ann N z y]

theorem ann_forward (N : ℕ) (j : Axis) (z : Site L) :
    ann N z * forward L (N+1) j =
      forward L N j * ann N z + ann N (z + step L j) := by
  rw [forward,forward,Matrix.mul_sum,Matrix.sum_mul]
  simp [ann_hop,sameSite,sum_add_distrib,ite_smul]

theorem ann_backward (N : ℕ) (j : Axis) (z : Site L) :
    ann N z * (forward L (N+1) j)ᵀ =
      (forward L N j)ᵀ * ann N z + ann N (z - step L j) := by
  rw [forward,forward,transpose_sum,transpose_sum, Matrix.mul_sum,Matrix.sum_mul]
  simp only [hop_transpose,ann_hop,sum_add_distrib]
  congr 1
  rw [Fintype.sum_eq_single (z-step L j)]
  · simp [sameSite]
  intro x hx
  have he : z ≠ x+step L j := fun h => hx (eq_sub_of_add_eq h.symm)
  simp [sameSite,he]

theorem ann_dia (N : ℕ) (j : Axis) (z : Site L) :
    ann N z * dia L (N+1) j =
      dia L N j * ann N z + (ann N (z + step L j) + ann N (z - step L j)) := by
  rw [dia,dia, Matrix.mul_add,Matrix.add_mul,ann_forward,ann_backward]
  abel

theorem count_cons (w : Landscape L) (x : Site L) (m : Fock L N) :
    countW w (x ::ₛ m) = countW w m + w x := by
  simp [countW,occ_cons,mul_add,sum_add_distrib,sameSite]

theorem pairs_cons (x : Site L) (m : Fock L N) :
    pairs (x ::ₛ m) = pairs m + occ m x := by
  have he (y : Site L) :
      (occ (x ::ₛ m) y:ℝ) * (occ (x ::ₛ m) y - (1:ℝ)) =
      (occ m y:ℝ) * (occ m y - (1:ℝ)) + (if y = x then (2:ℝ) * occ m y else 0) := by
    rw [occ_cons,sameSite]
    split <;> ring
  simp only [pairs,he,sum_add_distrib, sum_ite_eq', mem_univ,ite_true]
  ring

def vEnergy (g : ℝ) (w : Landscape L) (m : Fock L N) :=
  g * pairs m + (6*N + countW w m)

theorem ext_on (N : ℕ) (g : ℝ) (w : Landscape L) :
    extH N g w = diagonal (vEnergy g w) - ∑ j, dia L N j := by
  rw [extH,H,sub_add_eq_add_sub,diagonal_add]
  rfl

theorem ann_diag (N : ℕ) (g : ℝ) (w : Landscape L) (z : Site L) :
    ann N z * diagonal (vEnergy (N := N+1) g w) - diagonal (vEnergy (N := N) g w) * ann N z =
      (6+w z) • ann N z + g • (hop N z z * ann N z) := by
  ext m n
  rw [number,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,mul_diagonal,
    diagonal_mul,diagonal_mul,smul_eq_mul,smul_eq_mul]
  by_cases h : z ::ₛ m = n
  · subst n
    rw [vEnergy,vEnergy,pairs_cons,count_cons,Nat.cast_succ]
    ring
  simp [ann,h]

def changeOne (N : ℕ) (g : ℝ) (w : Landscape L) (z : Site L) :=
  ann N z * extH (N+1) g w - extH N g w * ann N z

theorem change_eq (N : ℕ) (g : ℝ) (w : Landscape L) (z : Site L) :
    changeOne N g w z =
      (6+w z) • ann N z + g • (hop N z z * ann N z) -
      ∑ j, (ann N (z+step L j) + ann N (z-step L j)) := by
  rw [changeOne,ext_on,ext_on, Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_sum,Matrix.sum_mul,← ann_diag]
  simp only [ann_dia,sum_add_distrib]
  abel

theorem change_transpose (N : ℕ) (g : ℝ) (w : Landscape L) (z : Site L) :
    extH (N+1) g w * (ann N z)ᵀ - (ann N z)ᵀ * extH N g w = (changeOne N g w z)ᵀ := by
  rw [changeOne,transpose_sub,transpose_mul,transpose_mul,ext_symm,ext_symm]

theorem preceding (N : ℕ) (x y : Site L) :
    ann N y * (hop N x x * ann N x)ᵀ =
      hop N x y * hop N x x + sameSite y x • hop N x x := by
  rw [transpose_mul,hop_transpose,← Matrix.mul_assoc,ann_cre,Matrix.add_mul,Matrix.smul_mul,
    Matrix.one_mul]

theorem ann_contact (N : ℕ) (x : Site L) :
    (ann N x)ᵀ * (hop N x x * ann N x) =
      diagonal (fun m => (occ m x : ℝ) * (occ m x - (1:ℝ))) := by
  have h := ann_hop N x x x
  rw [sameSite,ite_eq_left rfl,one_smul] at h
  rw [eq_sub_of_add_eq h.symm,Matrix.mul_sub, ← Matrix.mul_assoc, cre_ann, number]
  rw [diagonal_mul_diagonal,diagonal_sub]
  congr 1
  funext m
  ring

end BH

end

/-!
## A smoothed canonical removal inequality and domination of the annihilator
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem thermal_strip {A : SqR ι} (hA : Aᵀ = A) (β r : ℝ) (C D : Matrix κ ι ℝ) :
    (thermal A (β-r) * ((C * thermal A (r/2))ᵀ * (D * thermal A (r/2)))).trace =
    (thermal A β * (Cᵀ * D)).trace := by
  rw [transpose_mul,thermal_symm hA,Matrix.mul_assoc (thermal A (r/2)),← Matrix.mul_assoc,
    ← thermal_add hA,← Matrix.mul_assoc Cᵀ,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,← thermal_add hA,
    show r/2+(β-r+r/2) = β by ring,Matrix.mul_assoc]

theorem thermal_split {A : SqR ι} {D : SqR κ} (hA : Aᵀ = A) (hD : Dᵀ = D)
    (C : Matrix κ ι ℝ) (β r μ : ℝ) :
    (1+(β-r)*μ) * (thermal A β * (Cᵀ * C)).trace ≤
      (β-r) * (thermal A β * (Cᵀ * (D * C - C * A))).trace +
      Real.exp ((β-r)*μ) * (thermal D (β-r) * (C * thermal A r * Cᵀ)).trace := by
  have h := thermal_change hA hD (C * thermal A (r/2)) (β-r) μ
  have he : D * (C * thermal A (r/2)) - C * thermal A (r/2) * A =
      (D * C - C * A) * thermal A (r/2) := by
    rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,thermal_comm hA]
  rw [he,thermal_strip hA,thermal_strip hA,transpose_mul, thermal_symm hA, ← Matrix.mul_assoc (C * _),
    Matrix.mul_assoc C, ← thermal_add hA,add_halves] at h
  exact h

variable [Nonempty ι] [Nonempty κ]

def reverseMass (A : SqR ι) (D : SqR κ) (C : Matrix κ ι ℝ) (β r : ℝ) :=
  (total D β)⁻¹ * (thermal D (β-r) * (C * thermal A r * Cᵀ)).trace

theorem Gibbs_remove {A : SqR ι} {D : SqR κ} (hA : Aᵀ = A) (hD : Dᵀ = D)
    (C : Matrix κ ι ℝ) {β : ℝ} (hβ : 0 < β) (r μ : ℝ) :
    (1-(β-r)*μ) * (Gibbs A β * (Cᵀ * C)).trace +
      (β-r) * (Gibbs A β * (Cᵀ * (C * A - D * C))).trace ≤
      Real.exp (β*(pot A β-pot D β) - (β-r)*μ) * reverseMass A D C β r := by
  have h := mul_le_mul_of_nonneg_left (thermal_split hA hD C β r (-μ))
    (inv_nonneg.mpr (total_pos hA β).le)
  rw [show D * C - C * A = -(C * A - D * C) by abel,
    Matrix.mul_neg,Matrix.mul_neg,trace_neg] at h
  have he : Real.exp (β*(pot A β-pot D β) - (β-r)*μ) * (total D β)⁻¹ =
      Real.exp ((β-r)*(-μ)) * (total A β)⁻¹ := by
    rw [sub_eq_add_neg,add_comm,Real.exp_add, mul_sub β, Real.exp_sub,
      eq_inv_of_mul_eq_one_left (total_gap hA hβ),eq_inv_of_mul_eq_one_left (total_gap hD hβ),
      mul_assoc,div_mul_cancel₀ _ (inv_ne_zero (total_pos hD β).ne'),mul_neg]
  rw [reverseMass,← mul_assoc,he]
  simp only [Gibbs,Matrix.smul_mul, trace_smul, smul_eq_mul]
  linarith only [h]

theorem diffuse_zero (f : Landscape L) : diffuse 0 f = f := by
  rw [diffuse,walk_zero,one_mulVec]

theorem diffuse_constant (c : ℝ) (f : Landscape L) (r : ℝ) (x : Site L) :
    diffuse r (fun y => c*f y) x = c * diffuse r f x := by
  change (walk L r *ᵥ (c • f)) x = _
  rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
  rfl

theorem diffuse_time (r t : ℝ) {f : ℝ → Landscape L} {d : Landscape L}
    (hf : ∀ y, HasDerivAt (fun s => f s y) (d y) t) (x : Site L) :
    HasDerivAt (fun s => diffuse (r-s) (f s) x)
      (diffuse (r-t) (lap L *ᵥ f t + d) x) t := by
  let C (t : ℝ) : Matrix (Site L) Unit ℝ := Matrix.of fun y _ => f t y
  let D : Matrix (Site L) Unit ℝ := Matrix.of fun y _ => d y
  have hc : MatrixDeriv C D t := fun i _ => hf i
  have hh := (MatrixDeriv.reverse (r := r) (t := t) (walk_deriv L (r-t))).product hc
  rw [neg_neg,Matrix.mul_assoc,← Matrix.mul_add] at hh
  exact hh x ()

theorem diffuse_comparison {r : ℝ} (hr : 0 ≤ r) (b : ℝ)
    (f d : ℝ → Landscape L) (hf : ∀ t y, HasDerivAt (fun s => f s y) (d t y) t)
    (h : ∀ t ∈ Set.Icc 0 r, ∀ y, (lap L *ᵥ f t) y + d t y ≤ b * f t y) (x : Site L) :
    f r x ≤ Real.exp (b*r) * diffuse r (f 0) x := by
  let u (t : ℝ) := diffuse (r-t) (f t) x
  let v (t : ℝ) := diffuse (r-t) (lap L *ᵥ f t + d t) x
  let F (t : ℝ) := Real.exp (b*(r-t)) * u t
  let G (t : ℝ) := (Real.exp (b*(r-t)) * (-b)) * u t + Real.exp (b*(r-t)) * v t
  have dh (t : ℝ) : HasDerivAt F (G t) t := by
    have hc : HasDerivAt (fun z => b*(r-z)) (-b) t := by
      simpa using ((hasDerivAt_id' t).const_sub r).const_mul b
    exact hc.exp.mul (diffuse_time r t (hf t) x)
  have hh : AntitoneOn F (Set.Icc 0 r) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t _ => (dh t).continuousAt.continuousWithinAt)
      (fun t _ => (dh t).hasDerivWithinAt) ?_
    intro t ht
    have hm := interior_subset ht
    have hu := diffuse_mono (sub_nonneg.mpr hm.2)
      (f := lap L *ᵥ f t + d t) (g := fun y => b*f t y) (h t hm) x
    rw [diffuse_constant] at hu
    change v t ≤ b * u t at hu
    change G t ≤ 0
    unfold G
    linarith only [mul_le_mul_of_nonneg_left hu (Real.exp_pos (b*(r-t))).le]
  simpa only [F,u,sub_zero,sub_self,mul_zero,Real.exp_zero,one_mul,diffuse_zero] using
    hh (Set.left_mem_Icc.mpr hr) (Set.right_mem_Icc.mpr hr) hr

theorem ann_nonneg (x : Site L) (m : Fock L N) (n : Fock L (N+1)) :
    0 ≤ ann N x m n := by
  simp only [ann,of_apply]
  split <;> positivity

theorem thermal_ext_nonneg (g : ℝ) (w : Landscape L) {t : ℝ} (ht : 0 ≤ t) (i k : Fock L N) :
    0 ≤ thermal (extH N g w) t i k := thermal_nonneg (ext_off g w) ht _ _

theorem ann_bound_aux {g ω : ℝ} (hg : 0 ≤ g) (w : Landscape L) (hw : ∀ x, -ω ≤ w x)
    (V : Op L N) (U : Op L (N+1)) (hV : ∀ i j, 0 ≤ V i j) (hU : ∀ i j, 0 ≤ U i j)
    (m : Fock L N) (n : Fock L (N+1)) (x : Site L) :
    (lap L *ᵥ (fun y => (V * ann N y * U) m n)) x + (V * (-changeOne N g w x) * U) m n ≤
      ω * (V * ann N x * U) m n := by
  have hp (D : Matrix (Fock L N) (Fock L (N+1)) ℝ) (hd : ∀ i j, 0 ≤ D i j) :
      0 ≤ (V * D * U) m n :=
    sum_nonneg fun j _ => mul_nonneg (sum_nonneg fun i _ =>
      mul_nonneg (hV m i) (hd i j)) (hU j n)
  have ha := hp _ (ann_nonneg x)
  have hb := hp (hop N x x * ann N x) fun i j =>
    sum_nonneg fun k _ => mul_nonneg (hop_nonneg _ _ _ _) (ann_nonneg _ _ _)
  simp only [lap_vec,change_eq,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_sub,
    Matrix.mul_add,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.neg_apply,Matrix.sub_apply,Matrix.add_apply,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right (hw x) ha, mul_nonneg hg hb]

theorem ann_deriv (x : Site L) (N : ℕ) (g : ℝ) (w : Landscape L) (r t : ℝ) :
    MatrixDeriv (fun s => thermal (extH N g w) (r-s) * ann N x * thermal (extH (N+1) g w) s)
      (thermal (extH N g w) (r-t) * (-changeOne N g w x) * thermal (extH (N+1) g w) t) t := by
  have hh := ((MatrixDeriv.reverse (r := r) (t := t)
    (thermal_right (ext_symm N g w) (r-t))).right (ann N x)).product
    (thermal_left (ext_symm (N+1) g w) t)
  rw [changeOne,neg_sub,Matrix.mul_sub,Matrix.sub_mul,sub_eq_add_neg]
  simpa only [neg_neg,Matrix.mul_neg,Matrix.mul_assoc] using hh

theorem ann_walk {g ω r : ℝ} (hg : 0 ≤ g) (w : Landscape L) (hw : ∀ x, -ω ≤ w x)
    (hr : 0 ≤ r) (x : Site L) (m : Fock L N) (n : Fock L (N+1)) :
    (ann N x * thermal (extH (N+1) g w) r) m n ≤
      Real.exp (ω*r) * ∑ y, walk L r x y * (thermal (extH N g w) r * ann N y) m n := by
  let f (t : ℝ) (y : Site L) := (thermal (extH N g w) (r-t) * ann N y *
    thermal (extH (N+1) g w) t) m n
  let d (t : ℝ) (y : Site L) := (thermal (extH N g w) (r-t) * (-changeOne N g w y) *
    thermal (extH (N+1) g w) t) m n
  have hh := diffuse_comparison hr ω f d (fun t y => ann_deriv y N g w r t m n)
    (fun t ht y => ann_bound_aux hg w hw _ _ (thermal_ext_nonneg _ _ (sub_nonneg.mpr ht.2))
      (thermal_ext_nonneg _ _ ht.1) m n y) x
  simpa only [f,sub_self,sub_zero,evolution_zero,Matrix.one_mul,Matrix.mul_one,diffuse,
    mulVec,dotProduct] using hh

omit [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] in
theorem plus_trace_mono
    (A : SqR ι) (C : Matrix κ ι ℝ) (ha : ∀ i j, 0 ≤ A i j) (hc : ∀ i j, 0 ≤ C i j)
    {U V : Matrix ι κ ℝ} (h : ∀ i j, U i j ≤ V i j) :
    (A * (U * C)).trace ≤ (A * (V * C)).trace :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h j k) (hc k i)) (ha i j)

end BH

end

/-!
## Kinetic cost of the weighted reflection and its local balance inequality
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem reflect_left (a : Site L) (p : Landscape L) (D : Orb L) (x y : Site L) :
    (reflectOp a p * D) x y = p x * D (a-x) y := by
  simp [Matrix.mul_apply, reflectOp,ite_mul]

theorem reflect_right (a : Site L) (p : Landscape L) (D : Orb L) (x y : Site L) :
    (D * reflectOp a p) x y = D x (a-y) * p (a-y) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (a-y)]
  · simp [reflectOp]
  intro b hb
  have he : a-b ≠ y := fun h => hb (by rw [← h, sub_sub_cancel])
  simp [reflectOp,he]

def switchK (a : Site L) (p : Landscape L) : Orb L :=
  ad (reflectOp a p)ᵀ (ad (reflectOp a p) (neighbors L))

theorem switchK_entry (a : Site L) (p : Landscape L) (x y : Site L) :
    switchK a p x y =
      neighbors L x y * (p (a-x)^2+p y^2-p x*p y-p (a-x)*p (a-y)) := by
  rw [switchK, ad,reflect_transpose,Matrix.sub_apply,reflect_left,reflect_right,ad,
    Matrix.sub_apply,Matrix.sub_apply,reflect_left,reflect_right,reflect_left,reflect_right,
    sub_sub_cancel,sub_sub_cancel,reflect_neighbors]
  ring

theorem switchK_sym (a : Site L) (p : Landscape L) (x y : Site L) :
    switchK a p x y + switchK a p y x =
      neighbors L x y * ((p x-p y)^2+(p (a-x)-p (a-y))^2) := by
  rw [switchK_entry,switchK_entry,neighbors_symm y]
  ring

theorem switchK_nonneg (a : Site L) (p : Landscape L) (x y : Site L) :
    0 ≤ switchK a p x y + switchK a p y x := by
  rw [switchK_sym]
  exact mul_nonneg (neighbors_nonneg x y) (by positivity)

def fgrad (p : Landscape L) (x : Site L) := ∑ y, neighbors L x y * (p x-p y)^2

theorem switchK_row (a : Site L) (p : Landscape L) (x : Site L) :
    ∑ y, (switchK a p x y + switchK a p y x) = fgrad p x + fgrad p (a-x) := by
  simp only [switchK_sym, mul_add, sum_add_distrib,fgrad]
  congr 1
  refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun y => ?_
  change _ = neighbors L (a-x) (a-y) * _
  rw [reflect_neighbors]
  rfl

theorem sym_row_bound {ι : Type} [Fintype ι] (M : SqR ι) (f : ι → ℝ)
    (hn : ∀ x y, 0 ≤ M x y + M y x) :
    2 * (f ⬝ᵥ M *ᵥ f) ≤ ∑ x, (∑ y, (M x y + M y x)) * f x ^ 2 := by
  let u := fun x y => M x y * (f x*f y)
  let w := fun x y => (M x y + M y x) * f x ^ 2
  have hh : (∑ x, ∑ y, 2*(u x y + u y x)) ≤ ∑ x, ∑ y, (w x y + w y x) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    unfold u w
    linarith only [mul_nonneg (hn x y) (sq_nonneg (f x-f y))]
  simp only [← mul_sum, sum_add_distrib] at hh
  rw [sum_comm (f := fun x y => u y x),sum_comm (f := fun x y => w y x)] at hh
  have he : f ⬝ᵥ M *ᵥ f = ∑ x, ∑ y, u x y := by
    simp only [dotProduct,mulVec,mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_left_comm _ _ _
  rw [he]
  simp only [sum_mul]
  change _ ≤ ∑ x, ∑ y, w x y
  linarith only [hh]

theorem slot_row (A : Orb L) (X : Labels L N) (i : Fin N) :
    ∑ Y, slot i A X Y = ∑ y, A (X i) y := by
  simpa only [mulVec,dotProduct, mul_one] using slot_apply i A (fun _ => 1) X

theorem slot_switch (a : Site L) (p : Landscape L) (f : Field L N) (i : Fin N) :
    2 * (f ⬝ᵥ slot i (switchK a p) *ᵥ f) ≤
    ∑ X, (fgrad p (X i) + fgrad p (a-X i)) * f X ^ 2 := by
  let A := switchK a p
  have he (X Y : Labels L N) : slot i A X Y + slot i A Y X =
      slot i A X Y + slot i Aᵀ X Y := by rw [← slot_transpose, transpose_apply]
  have hn (X Y : Labels L N) : 0 ≤ slot i A X Y + slot i A Y X := by
    rw [he, slot_entry, slot_entry,transpose_apply]
    split
    · exact switchK_nonneg _ _ _ _
    exact le_of_eq (by ring)
  apply (sym_row_bound (slot i A) f hn).trans
  simp only [he,sum_add_distrib,slot_row,transpose_apply]
  simp only [← sum_add_distrib, A, switchK_row, le_refl]

theorem tier_switch (a : Site L) (p : Landscape L) (f : Field L N) :
    2 * (f ⬝ᵥ tier N (switchK a p) *ᵥ f) ≤
    ∑ X, (∑ i, (fgrad p (X i) + fgrad p (a-X i))) * f X ^ 2 := by
  rw [tier,sum_mulVec,dotProduct_sum,mul_sum]
  simp only [sum_mul]
  rw [sum_comm (s := (univ : Finset (Labels L N)))]
  exact sum_le_sum fun i _ => slot_switch a p f i

def particleBalance (g : ℝ) (w p : Landscape L) (a : Site L) (X : Labels L N) (i : Fin N) :=
  (p (X i)^2 + p (a-X i)^2) * (onsite g w (flipAt a i X) - onsite g w X) +
  2*g*p (X i)^2 * partners X i (a-X i) +
  (fgrad p (X i) + fgrad p (a-X i)) / 2

theorem switch_split (N : ℕ) (g : ℝ) (w p : Landscape L) (a : Site L) :
    ad (tier N (reflectOp a p)ᵀ) (ad (externalRaw N g w) (tier N (reflectOp a p))) =
    ad (tier N (reflectOp a p)ᵀ) (ad (diagonal (onsite g w)) (tier N (reflectOp a p))) +
    tier N (switchK a p) := by
  rw [externalRaw,switchK,← tier_ad,← tier_ad]
  unfold ad
  noncomm_ring

theorem switch_bound {g : ℝ} (hg : 0 ≤ g) (w p : Landscape L)
    (hp : ∀ x, 0 ≤ p x) (a : Site L) (f : Field L N) (hf : ∀ X, 0 ≤ f X)
    (hs : ∀ σ : Equiv.Perm (Fin N), ∀ Y : Labels L N, f (Y ∘ σ) = f Y) :
    f ⬝ᵥ ad (tier N (reflectOp a p)ᵀ) (ad (externalRaw N g w) (tier N (reflectOp a p))) *ᵥ f ≤
    ∑ X, ∑ i, particleBalance g w p a X i * f X ^ 2 := by
  rw [switch_split,add_mulVec,dotProduct_add]
  have he := tier_switch a p f
  apply (add_le_add le_rfl (show f ⬝ᵥ tier N (switchK a p) *ᵥ f ≤
    (∑ X, (∑ i, (fgrad p (X i) + fgrad p (a-X i))) * f X ^ 2) / 2 by linarith only [he])).trans
  rw [dotProduct,sum_div,← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  apply (add_le_add (mul_le_mul_of_nonneg_left (onsite_pointwise hg w a p hp f hf hs X) (hf X))
    le_rfl).trans
  rw [mul_sum,sum_mul,sum_div,← sum_add_distrib]
  refine sum_le_sum fun i _ => le_of_eq ?_
  unfold particleBalance
  ring

theorem reflection_test (N : ℕ) {g β : ℝ} (hg : 0 ≤ g) (hβ : 0 < β)
    (w p : Landscape L) (hp : ∀ x, 0 ≤ p x) (a : Site L) :
    0 ≤ ∑ m : Fock L N, ∑ X, ∑ i, particleBalance g w p a X i * (halfCol g β w m X)^2 :=
  (ext_variation N g hβ w (reflectOp a p)).trans (sum_le_sum fun m _ =>
    switch_bound hg w p hp a _ (halfCol_nonneg g hβ.le w m) (halfCol_perm g β w m))

end BH

end

/-!
## An averaged reflection inequality relating local population to total contact
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def weightSize (p : Landscape L) := ∑ x, p x ^ 2

def weightedN (p : Landscape L) (X : Labels L N) := ∑ i, p (X i)^2

def reservoir (p : Landscape L) (X : Labels L N) (i : Fin N) := ∑ y, p y ^ 2 * partners X i y

theorem reservoir_total (p : Landscape L) (X : Labels L N) :
    ∑ i, reservoir p X i ≤ N * weightedN p X := by
  have h (i : Fin N) : reservoir p X i ≤ weightedN p X := by
    unfold reservoir partners
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun k _ => ?_
    by_cases e : i = k
    · simp [e, sq_nonneg]
    simp [e, sameSite]
  simpa [sum_const, nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => h i)

theorem partners_total (X : Labels L N) (i : Fin N) :
    ∑ y, partners X i y ≤ (N:ℝ) := by
  unfold partners
  rw [sum_comm]
  have h (k : Fin N) : ∑ y, (if i = k then 0 else sameSite y (X k)) ≤ 1 := by
    by_cases e : i = k <;> simp [e, sameSite]
  simpa [nsmul_eq_mul] using sum_le_sum (s := univ) fun k _ => h k

theorem balance_one {g r d : ℝ} (hg : 0 ≤ g) (w p : Landscape L)
    (hw : ∀ x y, w y - w x ≤ d) (hp : ∀ x, fgrad p x ≤ 2*r*p x^2)
    (X : Labels L N) (i : Fin N) (a : Site L) :
    particleBalance g w p a X i ≤
      3*g*p (X i)^2 * partners X i (a-X i) +
      g * (p (a-X i)^2 * partners X i (a-X i)) -
      g * p (a-X i)^2 * partners X i (X i) +
      (r+d)*(p (X i)^2+p (a-X i)^2) := by
  rw [particleBalance, onsite_flip]
  linarith only [hp (X i), hp (a-X i),
    mul_le_mul_of_nonneg_left (hw (X i) (a-X i)) (add_nonneg (sq_nonneg (p (X i))) (sq_nonneg (p (a-X i)))),
    mul_nonneg (mul_nonneg hg (sq_nonneg (p (X i)))) (partners_nonneg X i (X i))]

theorem translate_all (x : Site L) (f : Landscape L) :
    ∑ a, f (a-x) = ∑ y, f y := (Equiv.subRight x).sum_comp f

theorem balance_particle {g r d : ℝ} (hg : 0 ≤ g) (w p : Landscape L)
    (hw : ∀ x y, w y - w x ≤ d) (hp : ∀ x, fgrad p x ≤ 2*r*p x^2)
    (X : Labels L N) (i : Fin N) :
    (∑ a, particleBalance g w p a X i) ≤
      3*g*p (X i)^2*N + g * reservoir p X i -
      g * weightSize p * partners X i (X i) +
      (r+d)*(volume L * p (X i)^2 + weightSize p) := by
  apply (sum_le_sum fun a _ => balance_one hg w p hw hp X i a).trans
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  rw [translate_all _ (partners X i), translate_all _ (fun y => p y ^2 * partners X i y),
    translate_all _ (fun y => p y^2)]
  exact add_le_add (sub_le_sub_right
    (add_le_add (mul_le_mul_of_nonneg_left (partners_total X i) (by positivity)) le_rfl) _) le_rfl

theorem balance_average {g r d : ℝ} (hg : 0 ≤ g) (w p : Landscape L)
    (hw : ∀ x y, w y - w x ≤ d) (hp : ∀ x, fgrad p x ≤ 2*r*p x^2)
    (X : Labels L N) :
    (∑ a, ∑ i, particleBalance g w p a X i) ≤
      (4*g*rho L N+r+d)*volume L * weightedN p X +
      (r+d)*weightSize p*N - 2*g*weightSize p*pairs (pack X) := by
  rw [sum_comm]
  apply (sum_le_sum fun i _ => balance_particle hg w p hw hp X i).trans
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_fin,partners_sum]
  have he := rho_volume L N
  have hr := mul_le_mul_of_nonneg_left (reservoir_total p X) hg
  unfold weightedN at *
  linarith only [hr,congrArg (fun t => 4*g*t*(∑ i, p (X i)^2)) he]

theorem diagonal_half (N : ℕ) (g β : ℝ) (w : Landscape L) (u : Fock L N → ℝ) :
    ∑ m : Fock L N, ∑ X, u (pack X) * (halfCol g β w m X)^2 =
    (thermal (extH N g w) β * diagonal u).trace := by
  have ha : Acts (diagonal (fun X => u (pack X))) (diagonal u) := by
    rw [acts_iff]
    intro v
    funext X
    rw [B_diag,mulVec_diagonal]
  rw [← ha.half]
  simp only [dotProduct,mulVec_diagonal]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def testAvg (g β : ℝ) (w : Landscape L) (u : Fock L N → ℝ) :=
  (Gibbs (extH N g w) β * diagonal u).trace

theorem testAvg_eq (g β : ℝ) (w : Landscape L) (u : Fock L N → ℝ) :
    total (extH N g w) β * testAvg g β w u =
      ∑ m : Fock L N, ∑ X, u (pack X) * (halfCol g β w m X)^2 := by
  rw [testAvg, Gibbs,Matrix.smul_mul,trace_smul,smul_eq_mul,
    mul_inv_cancel_left₀ (total_pos (ext_symm _ _ _) β).ne',diagonal_half]

theorem testAvg_diag (g β : ℝ) (w : Landscape L) (u : Fock L N → ℝ) :
    testAvg g β w u = ∑ m, Gibbs (extH N g w) β m m * u m := by
  simp only [testAvg,trace,diag_apply,mul_diagonal]

theorem Gibbs_pos_diag (g : ℝ) {β : ℝ} (hβ : 0 ≤ β) (w : Landscape L) (m : Fock L N) :
    0 ≤ Gibbs (extH N g w) β m m := by
  rw [Gibbs,Matrix.smul_apply,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (total_pos (ext_symm _ _ _) _).le)
    (thermal_nonneg (ext_off g w) hβ _ _)

theorem balance_trace (N : ℕ) {g β r d : ℝ} (hg : 0 ≤ g) (hβ : 0 < β)
    (w p : Landscape L) (hw : ∀ x y, w y - w x ≤ d) (hp : ∀ x, fgrad p x ≤ 2*r*p x^2)
    (hn : ∀ x, 0 ≤ p x) :
    2*g*weightSize p*testAvg g β w (@pairs L N) ≤
    (4*g*rho L N+r+d)*volume L * testAvg g β w (countW (fun x => p x^2) (N := N)) +
    (r+d)*weightSize p*N := by
  let u := countW (N := N) (fun x => p x^2)
  have he : ∀ X : Labels L N, weightedN p X = u (pack X) :=
    fun X => (count_labels (fun x => p x^2) X).symm
  have h := sum_nonneg (s := univ) fun a _ => reflection_test N hg hβ w p hn a
  rw [sum_comm] at h
  have hi : 0 ≤ ∑ m : Fock L N, ∑ X,
      ((4*g*rho L N+r+d)*volume L * u (pack X) +
        (r+d)*weightSize p*N - 2*g*weightSize p*pairs (pack X)) *
      (halfCol g β w m X)^2 := by
    apply h.trans
    refine sum_le_sum fun m _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun X _ => ?_
    simp only [← sum_mul]
    rw [← he]
    exact mul_le_mul_of_nonneg_right (balance_average hg w p hw hp X) (sq_nonneg _)
  have hh := halfCol_mass N g β w
  have hu := testAvg_eq g β w u
  have hv := testAvg_eq g β w (@pairs L N)
  simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib,
    mul_assoc, ← mul_sum] at hi
  unfold mass at hh
  rw [← hu,← hv,hh] at hi
  apply le_of_mul_le_mul_left _ (total_pos (ext_symm N g w) β)
  change _ ≤ _ * ((4*g*rho L N+r+d)*volume L * testAvg g β w u + _)
  linarith only [hi]

end BH

end

/-!
## Weak external fields, the interaction density, and transfer of bulk density to a profile
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def freeK (L N : ℕ) : Op L N := extH N 0 (0 : Landscape L)

theorem count_zero (m : Fock L N) : countW (0 : Landscape L) m = 0 := by
  simp [countW]

theorem ext_zero (L N : ℕ) (g : ℝ) :
    extH N g (0 : Landscape L) = H L N g + (6*N:ℝ) • 1 := by
  simp only [extH,count_zero,add_zero, smul_one_eq_diagonal]

theorem ext_field (N : ℕ) (g : ℝ) (w : Landscape L) :
    extH N g w = extH N g (0 : Landscape L) + diagonal (countW w) := by
  rw [extH,extH,add_assoc,diagonal_add]
  simp only [count_zero,add_zero]

theorem ext_split (N : ℕ) (g : ℝ) (w : Landscape L) :
    extH N g w = freeK L N + g • diagonal pairs + diagonal (countW w) := by
  rw [ext_field, freeK, ext_zero,ext_zero,H,H,← diagonal_smul]
  simp only [zero_mul,diagonal_zero,
    show g • (@pairs L N) = (fun m => g * pairs m) from rfl]
  abel

theorem ext_thermal (L N : ℕ) (g β : ℝ) :
    thermal (extH N g (0 : Landscape L)) β = Real.exp (-β*(6*N)) • heat L N g β := by
  rw [ext_zero, thermal,smul_add,smul_smul,scalar_shift]
  rw [spectral, exp_spectral _ (modes_left L N g)]
  rfl

theorem ext_total (L N : ℕ) (g β : ℝ) :
    total (extH N g (0 : Landscape L)) β = Real.exp (-β*(6*N)) * Z L N g β := by
  rw [total,ext_thermal,trace_smul,smul_eq_mul]
  rfl

theorem ext_pot (L N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 < β) :
    pot (extH N g (0 : Landscape L)) β = 6*N - Real.log (Z L N g β) / β := by
  rw [pot,ext_total,Real.log_mul (Real.exp_pos _).ne' (Z_strict L N g _).ne', Real.log_exp]
  field_simp
  ring

theorem ext_state (L N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 < β) :
    Gibbs (extH N g (0 : Landscape L)) β = state L N g β⁻¹ := by
  rw [Gibbs,ext_total,ext_thermal,heat_gibbs L N g hβ,smul_smul,smul_smul,mul_assoc,
    inv_mul_cancel₀ (mul_pos (Real.exp_pos _) (Z_strict L N g _)).ne', one_smul]

theorem ext_uniform (N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 < β) (w : Landscape L) :
    testAvg (N := N) g β 0 (countW w) = rho L N * (∑ x, w x) := by
  have he : diagonal (countW w) = ∑ x, w x • hop N x x := by
    ext m n
    rw [Matrix.sum_apply]
    simp only [number, Matrix.smul_apply,smul_eq_mul,diagonal_apply,countW]
    by_cases h : m = n <;> simp [h]
  rw [testAvg, ext_state L N g hβ, he]
  change avg g β⁻¹ _ = _
  rw [avg_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [avg_smul,mul_comm]
  rw [← gamma_diag N g β⁻¹ x]
  rfl

theorem ext_trial (N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 < β) (w : Landscape L) :
    pot (extH N g w) β ≤ trial L N g + rho L N * ∑ x, w x := by
  have hh := pot_comparison (ext_symm N g 0) (ext_symm N g w) hβ
  rw [show extH N g w - extH N g (0 : Landscape L) = diagonal (countW w) by
        rw [ext_field N g w, add_sub_cancel_left],
    ← testAvg, ext_uniform N g hβ, ext_pot L N g hβ] at hh
  have ht : 6*N - trial L N g ≤ Real.log (Z L N g β) / β :=
    (le_div_iff₀ hβ).mpr (by rw [mul_comm]; exact logZ_trial _ _ _ hβ)
  linarith only [hh,ht]

theorem freeK_eighth (L N : ℕ) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (hw : u^2 ≤ β/8) :
    -(7/2 * volume L / u^3 / β) ≤ pot ((1/8:ℝ) • freeK L N) β := by
  have ht : total ((1/8:ℝ) • freeK L N) β = total (extH N 0 (0 : Landscape L)) (β/8) := by
    rw [total, thermal, smul_smul, freeK, total,thermal, show -β*(1/8) = -(β/8) by ring]
  rw [pot,ht,ext_total,Real.log_mul (Real.exp_pos _).ne' (Z_strict L N 0 _).ne', Real.log_exp]
  have h := entropy_box L N 0 (β/8)⁻¹ hu hw
  rw [entropy_thermal _ _ _ (by positivity : 0 < β/8)] at h
  rw [← neg_div]
  apply div_le_div_of_nonneg_right _ hβ.le
  linarith only [h,mul_le_mul_of_nonneg_left (kinetic_bound L N le_rfl (β/8)⁻¹)
    (show 0 ≤ β/8 by positivity)]

def meanK (N : ℕ) (g β : ℝ) (w : Landscape L) :=
  (Gibbs (extH N g w) β * freeK L N).trace

theorem ext_energy (N : ℕ) (g : ℝ) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (hw : u^2 ≤ β/8)
    (w : Landscape L) :
    7/8 * meanK N g β w + g * testAvg g β w (@pairs L N) +
      testAvg (N := N) g β w (countW w) ≤
      pot (extH N g w) β + 7/2 * volume L / u^3 / β := by
  have he : ((1/8:ℝ) • freeK L N)ᵀ = (1/8:ℝ) • freeK L N := by
    rw [transpose_smul, freeK, ext_symm]
  have h := pot_comparison (ext_symm N g w) he hβ
  have hd : (1/8:ℝ) • freeK L N - extH N g w =
      (1/8:ℝ) • freeK L N - (freeK L N + g • diagonal pairs + diagonal (countW w)) :=
    congrArg _ (ext_split N g w)
  rw [hd, mul_sub, mul_add,mul_add, Matrix.mul_smul,Matrix.mul_smul,trace_sub,
    trace_add,trace_add,trace_smul,trace_smul, smul_eq_mul,smul_eq_mul] at h
  unfold testAvg meanK
  linarith only [h, freeK_eighth L N hβ hu hw]

theorem freeK_form (v : Fock L N → ℝ) :
    v ⬝ᵥ freeK L N *ᵥ v = ∑ j, grad (B L N *ᵥ v) j := by
  rw [freeK,ext_zero,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  simpa only [zero_mul,zero_add] using energy_labels 0 v

theorem meanK_trace (N : ℕ) (g β : ℝ) (w : Landscape L) :
    total (extH N g w) β * meanK N g β w = ∑ m : Fock L N, ∑ j, grad (halfCol g β w m) j := by
  rw [meanK, Gibbs,Matrix.smul_mul,trace_smul,smul_eq_mul,
    mul_inv_cancel_left₀ (total_pos (ext_symm _ _ _) β).ne']
  let M := thermal (extH N g w) (β/2)
  have he : M * M = thermal (extH N g w) β := by
    unfold M
    rw [← thermal_add (ext_symm _ _ _), add_halves]
  have hs : Mᵀ = M := thermal_symm (ext_symm _ _ _) _
  have hh (m : Fock L N) : ∑ j, grad (halfCol g β w m) j = M.col m ⬝ᵥ freeK L N *ᵥ M.col m :=
    (freeK_form (M.col m)).symm
  simp_rw [hh]
  change _ = (Mᵀ * (freeK L N * M)).trace
  rw [hs, ← Matrix.mul_assoc, trace_mul_cycle, he]

theorem meanK_nonneg (N : ℕ) (g β : ℝ) (w : Landscape L) : 0 ≤ meanK N g β w := by
  apply nonneg_of_mul_nonneg_right _ (total_pos (ext_symm N g w) β)
  rw [meanK_trace]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => grad_nonneg _ _

theorem testAvg_nonneg (N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (w : Landscape L) (u : Fock L N → ℝ) (hu : ∀ m, 0 ≤ u m) :
    0 ≤ testAvg g β w u := by
  rw [testAvg_diag]
  exact sum_nonneg fun m _ => mul_nonneg (Gibbs_pos_diag g hβ w m) (hu m)

theorem countW_nonneg {w : Landscape L} (hw : ∀ x, 0 ≤ w x) (m : Fock L N) :
    0 ≤ countW w m := sum_nonneg fun x _ => mul_nonneg (hw x) (Nat.cast_nonneg _)

theorem count_bound (N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (w : Landscape L) {v : Landscape L} {a : ℝ} (hv : ∀ x, v x ≤ a) :
    testAvg (N := N) g β w (countW v) ≤ a*N := by
  have hh (m : Fock L N) : countW v m ≤ a*N := by
    apply (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hv x) (Nat.cast_nonneg (occ m x))).trans
    rw [← mul_sum,← Nat.cast_sum,occupation_sum]
  rw [testAvg_diag]
  apply (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hh m) (Gibbs_pos_diag g hβ w m)).trans
  rw [← sum_mul]
  change (Gibbs (extH N g w) β).trace * _ ≤ _
  rw [Gibbs_trace (ext_symm _ _ _),one_mul]

variable {g h : ℝ}

theorem Scale.form_lower (s : Scale L N g h) (f : Field L N) :
    (trial L N g - 9/10 * errorScale L N g) * mass f ≤
      g * (∑ X, pairs (pack X) * f X ^ 2) + 3/4 * ∑ j, grad f j := by
  obtain ⟨n,hn,hl,hw,ha⟩ := s.side
  let b := neumann L n hn hl
  have hgap (x) (hx : x ∈ (cube L n).erase b.z) : 16 * g * rho L N ≤ b.e x := by
    apply le_trans _ (gap_box (show x ∈ (cube L n).erase 0 from hx))
    rw [le_div_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2)
      (mul_pos s.coupling s.ρ).le
    linarith only [h₁,s.identity]
  have htrace : g / (cube L n).card * invTrace b ≤ 7/4 * g := by
    rw [cube_card hl, Nat.cast_pow]
    apply (mul_le_mul_of_nonneg_left (invTrace_cube L n hn hl)
      (div_nonneg s.coupling.le (by positivity))).trans
    exact le_of_eq (by field_simp)
  have he := averaged_contact b s.coupling s.number hgap
    (htrace.trans (by linarith [s.small])) (boxKinetic_cube _ _) f
  have h₁ := mul_le_mul_of_nonneg_right htrace
    (show 0 ≤ g * rho L N * N from mul_nonneg (mul_pos s.coupling s.ρ).le (Nat.cast_nonneg N))
  rw [trial_rho]
  have h₂ := s.volume_loss hn hl ha
  have h₃ := s.error_pos
  unfold errorScale at *
  have hm : 0 ≤ mass f := sum_nonneg fun _ _ => sq_nonneg _
  have hs : 2 * (g * rho L N * N / 2 - g*N / (2*volume L) -
      9/10 * (g * (g * rho L N) * N)) ≤
      (1 - g / (cube L n).card * invTrace b) * g * rho L N * N - g*N/(cube L n).card := by
    rw [show g*N/(cube L n).card = 2*(g*N/(2*(cube L n).card)) by ring]
    linarith only [h₁,h₂,h₃]
  linarith only [(mul_le_mul_of_nonneg_right hs hm).trans he]

theorem Scale.ext_lower (s : Scale L N g h) (β : ℝ) (w : Landscape L) :
    trial L N g - 9/10 * errorScale L N g ≤
      g * testAvg g β w (@pairs L N) + 3/4 * meanK N g β w := by
  have hz := total_pos (ext_symm N g w) β
  apply le_of_mul_le_mul_left _ hz
  rw [mul_add,mul_left_comm _ g, testAvg_eq, mul_left_comm _ (3/4:ℝ),meanK_trace]
  have he := sum_le_sum (s := univ) fun m _ => s.form_lower (halfCol g β w m)
  simp only [sum_add_distrib,← mul_sum,halfCol_mass] at he
  simpa only [mul_comm (total (extH N g w) β)] using he

theorem Scale.ext_upper (s : Scale L N g h) {β : ℝ} (hβ : h^2 ≤ β) (w : Landscape L) :
    7/8 * meanK N g β w + g * testAvg g β w (@pairs L N) +
      testAvg (N := N) g β w (countW w) ≤ pot (extH N g w) β + errorScale L N g / 40 := by
  have hh := s.pos
  have hb : 0 < β := (pow_pos hh 2).trans_le hβ
  apply (ext_energy N g hb (show 0 < h/3 by positivity) (by nlinarith [sq_nonneg h]) w).trans
  apply add_le_add_right
  rw [div_le_iff₀ hb, s.volume_eq]
  apply le_trans _ (mul_le_mul_of_nonneg_left hβ (div_nonneg s.error_pos.le (by norm_num)))
  rw [div_mul_eq_mul_div (errorScale L N g), mul_comm (errorScale _ _ _), s.rescaled]
  have hg := s.coupling
  have hn : (0:ℝ) < N := by exact_mod_cast s.number
  field_simp
  linarith only [s.size]

theorem Scale.bulk (s : Scale L N g h) : (3:ℝ)*10^11 ≤ rho L N * h^3 := by
  apply le_of_mul_le_mul_right _ s.coupling
  rw [s.higher]
  linarith only [s.size,s.small]

theorem Scale.many (s : Scale L N g h) (hl : h ≤ L+3) : (3:ℝ)*10^11 ≤ N := by
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.pos.le hl 3) s.ρ.le
  rw [← BH.volume_eq,rho_volume] at hh
  exact s.bulk.trans hh

theorem Scale.positive_contact (s : Scale L N g h) (hl : h ≤ L+3)
    {β : ℝ} (hβ : h^2 ≤ β) (w : Landscape L) (hw : ∀ x, 0 ≤ w x)
    (hw' : ∀ x, w x ≤ g * rho L N / 10000) :
    998/1000 * (g * rho L N * N) ≤ 2*g * testAvg g β w (@pairs L N) := by
  have hp := (pow_pos s.pos 2).trans_le hβ
  have hn : (0:ℝ) < N := by exact_mod_cast s.number
  have hu := s.ext_upper hβ w
  have ht := ext_trial N g hp w
  have hf : rho L N * ∑ x, w x ≤ g * rho L N * N / 10000 := by
    apply (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hw' x) s.ρ.le).trans
    rw [sum_const, card_univ, nsmul_eq_mul]
    change rho L N * (volume L * _) ≤ _
    rw [← mul_assoc, rho_volume]
    exact le_of_eq (by ring)
  have hk := s.ext_lower β w
  have ht0 := testAvg_nonneg N g hp.le w (countW w) (countW_nonneg hw)
  have hc : trial L N g ≥ (49999/100000) * (g * rho L N * N) := by
    rw [trial_rho,show g * (N:ℝ) / (2 * volume L) = g * rho L N / 2 by unfold rho; ring]
    linarith only [mul_le_mul_of_nonneg_left (s.many hl) (mul_pos s.coupling s.ρ).le,
      mul_pos s.coupling s.ρ]
  have he : errorScale L N g ≤ (g * rho L N * N) / 2^26 := by
    unfold errorScale
    linarith only [mul_le_mul_of_nonneg_right s.small (mul_pos (mul_pos s.coupling s.ρ) hn).le]
  linarith only [hu,ht,hf,hk,ht0,hc,he,mul_pos (mul_pos s.coupling s.ρ) hn]

/-- An external field of amplitude u/10000 cannot empty a profile with
local Dirichlet cost at most 3u/4. Here u = gρ. -/
theorem Scale.population (s : Scale L N g h) (hl : h ≤ L+3)
    {β : ℝ} (hβ : h^2 ≤ β) (w p : Landscape L) (hw : ∀ x, 0 ≤ w x)
    (hw' : ∀ x, w x ≤ g*rho L N / 10000)
    (hp : ∀ x, fgrad p x ≤ 2*(3/4*(g*rho L N))*p x^2)
    (hn : ∀ x, 0 ≤ p x) :
    rho L N * weightSize p / 20 ≤ testAvg (N := N) g β w (countW (fun x => p x^2)) := by
  have hb := (pow_pos s.pos 2).trans_le hβ
  have ht := balance_trace N s.coupling.le hb w p
    (fun x y => (sub_le_self _ (hw x)).trans (hw' y)) hp hn
  have hv := volume_pos L
  have hpos := mul_pos s.coupling s.ρ
  have hs : 0 ≤ weightSize p := sum_nonneg fun _ _ => sq_nonneg _
  have hc := mul_le_mul_of_nonneg_left (s.positive_contact hl hβ w hw hw') hs
  have ha : 0 < (4*g*rho L N+3/4*(g*rho L N)+g*rho L N/10000)*volume L :=
    mul_pos (by linarith only [hpos]) hv
  apply le_of_mul_le_mul_left _ ha
  have he : (4*g*rho L N+3/4*(g*rho L N)+g*rho L N/10000)*volume L *
      (rho L N * weightSize p / 20) =
      (4*g*rho L N+3/4*(g*rho L N)+g*rho L N/10000)*N*weightSize p / 20 := by
    linear_combination (4*g*rho L N+3/4*(g*rho L N)+g*rho L N/10000)*weightSize p/20 *
      rho_volume L N
  rw [he]
  linarith only [ht,hc,mul_nonneg (mul_nonneg hpos.le hs) (Nat.cast_nonneg (α := ℝ) N)]

theorem Scale.raise (s : Scale L N g h) (hl : h ≤ L+3)
    {β : ℝ} (hβ : h^2 ≤ β) (p : Landscape L)
    (hp : ∀ x, fgrad p x ≤ 2*(3/4*(g*rho L N))*p x^2)
    (hn : ∀ x, 0 ≤ p x) (hm : ∀ x, p x ≤ 1) :
    let u := g*rho L N / 10000
    let w := fun x => u * p x^2
    u * (rho L N * weightSize p / 20) ≤
      pot (extH N g w) β - pot (extH N g (0 : Landscape L)) β := by
  intro u w
  have hu : 0 ≤ u := div_nonneg (mul_pos s.coupling s.ρ).le (by norm_num)
  have hw (x) : 0 ≤ w x := mul_nonneg hu (sq_nonneg _)
  have hw' (x) : w x ≤ u := mul_le_of_le_one_right hu (by nlinarith [hm x,hn x])
  have hq := mul_le_mul_of_nonneg_left (s.population hl hβ w p hw hw' hp hn) hu
  have hc := pot_comparison (ext_symm N g w) (ext_symm N g 0) ((pow_pos s.pos 2).trans_le hβ)
  have he : extH N g 0 - extH N g w =
      -(u • diagonal (countW (fun x => p x ^ 2))) := by
    rw [ext_field N g w, sub_add_cancel_left, ← diagonal_smul]
    congr 2
    funext m
    simp only [countW,w,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]
  rw [he,mul_neg,Matrix.mul_smul,trace_neg,trace_smul,smul_eq_mul, ← testAvg] at hc
  linarith only [hq,hc]

end BH

end

/-!
## Spatially averaged one-body correlations in a nonuniform field
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def meanOp (N : ℕ) (g β : ℝ) (w : Landscape L) : Op L N →ₗ[ℝ] ℝ where
  toFun A := (Gibbs (extH N g w) β * A).trace
  map_add' A D := by rw [mul_add,trace_add]
  map_smul' c A := by simp only [Matrix.mul_smul,trace_smul,RingHom.id_apply]

theorem meanOp_one (N : ℕ) (g β : ℝ) (w : Landscape L) :
    meanOp N g β w 1 = 1 := by
  change (Gibbs (extH N g w) β * 1).trace = 1
  rw [mul_one,Gibbs_trace (ext_symm _ _ _)]

theorem meanOp_diag (g β : ℝ) (w : Landscape L) (f : Fock L N → ℝ) :
    meanOp N g β w (diagonal f) = testAvg g β w f := rfl

theorem meanOp_T (g β : ℝ) (w : Landscape L) (A : Op L N) :
    meanOp N g β w Aᵀ = meanOp N g β w A := by
  change (Gibbs (extH N g w) β * Aᵀ).trace = _
  rw [← trace_transpose,transpose_mul,transpose_transpose,Gibbs_symm (ext_symm _ _ _),
    trace_mul_comm]
  rfl

theorem meanOp_pos (g β : ℝ) (w : Landscape L) (A : Op L N)
    (h : ∀ v, 0 ≤ v ⬝ᵥ A *ᵥ v) : 0 ≤ meanOp N g β w A := by
  have ha := ext_symm N g w
  obtain ⟨U,E,hu,he⟩ := split_real ha
  change 0 ≤ (Gibbs (extH N g w) β * A).trace
  rw [Gibbs, Matrix.smul_mul,trace_smul,smul_eq_mul,thermal_form hu he,trace_spectral]
  exact mul_nonneg (inv_nonneg.mpr (total_pos ha _).le)
    (sum_nonneg fun i _ => mul_nonneg (weight_pos _ _).le (h _))

theorem meanOp_nonneg (g : ℝ) {β : ℝ} (hβ : 0 ≤ β) (w : Landscape L) (A : Op L N)
    (h : ∀ m n, 0 ≤ A m n) : 0 ≤ meanOp N g β w A := by
  change 0 ≤ (Gibbs (extH N g w) β * A).trace
  simp only [trace,diag_apply,Matrix.mul_apply,Gibbs,Matrix.smul_apply,smul_eq_mul]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (total_pos (ext_symm _ _ _) _).le)
      (thermal_nonneg (ext_off g w) hβ _ _)) (h _ _)

def oneBody (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :=
  meanOp N g β w (hop N x y)

theorem oneBody_symm (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :
    oneBody N g β w x y = oneBody N g β w y x := by
  rw [oneBody, oneBody,← hop_transpose N x y,meanOp_T]

theorem oneBody_trace (N : ℕ) (g β : ℝ) (w : Landscape L) :
    ∑ x, oneBody N g β w x x = N := by
  unfold oneBody
  rw [← map_sum,number_total,map_smul,smul_eq_mul,meanOp_one,mul_one]

theorem oneBody_nonneg (N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 ≤ β) (w : Landscape L)
    (x y : Site L) : 0 ≤ oneBody N g β w x y :=
  meanOp_nonneg g hβ w _ (hop_nonneg x y)

theorem meanOp_factor (g β : ℝ) (w : Landscape L) (A : Op L N) :
    let R := thermal (extH N g w) (β/2)
    meanOp N g β w A =
      (total (extH N g w) β)⁻¹ * (Rᵀ * (A * R)).trace := by
  intro R
  have he : R * R = thermal (extH N g w) β := by
    unfold R
    rw [← thermal_add (ext_symm _ _ _),add_halves]
  have ht : Rᵀ = R := thermal_symm (ext_symm _ _ _) _
  change (Gibbs (extH N g w) β * A).trace = _
  rw [ht, ← Matrix.mul_assoc,trace_mul_cycle,he,Gibbs,Matrix.smul_mul,trace_smul,smul_eq_mul]

theorem oneBody_gram (N : ℕ) (g β : ℝ) (w : Landscape L) :
    ∃ (ι : Type) (_ : Fintype ι) (v : Site L → ι → ℝ), ∀ x y,
      oneBody N g β w x y = ∑ k, v x k * v y k := by
  cases N with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ _ => 0,fun x y => ?_⟩
    simp only [oneBody, hop_zero, map_zero, mul_zero,sum_const_zero]
  | succ N =>
    let A := extH (N+1) g w
    let R := thermal A (β/2)
    let c := Real.sqrt (total A β)⁻¹
    let V (x : Site L) := ann N x * R
    refine ⟨Fock L (N+1) × Fock L N, inferInstance,
      fun x k => c * V x k.2 k.1,fun x y => ?_⟩
    rw [oneBody,meanOp_factor]
    have he : Rᵀ * (hop (N+1) x y * R) = (V x)ᵀ * V y := by
      rw [← cre_ann]
      unfold V
      rw [transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc]
    change (total A β)⁻¹ * (Rᵀ * (hop (N+1) x y * R)).trace = _
    rw [he,trace,Fintype.sum_prod_type,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply,Matrix.mul_apply,mul_sum]
    have hc : c^2 = (total A β)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr (total_pos (ext_symm _ _ _) _).le)
    refine sum_congr rfl fun k _ => ?_
    rw [transpose_apply,← hc]
    ring

def coh (N : ℕ) (g β : ℝ) (w : Landscape L) (z : Site L) :=
  ∑ a, oneBody N g β w a (a+z)

def incoh (N : ℕ) (g β : ℝ) (w : Landscape L) (z : Site L) :=
  N - coh N g β w z

theorem coh_translate (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :
    ∑ a, oneBody N g β w (x+a) (y+a) = coh N g β w (y-x) := by
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun a => ?_
  change _ = oneBody N g β w (x+a) (x+a+(y-x))
  rw [show x+a+(y-x)=y+a by abel]

theorem coh_pair (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :
    coh N g β w (y-x) = coh N g β w (x-y) := by
  rw [← coh_translate,← coh_translate]
  exact sum_congr rfl fun a _ => oneBody_symm _ _ _ _ _ _

theorem coh_zero (N : ℕ) (g β : ℝ) (w : Landscape L) : coh N g β w 0 = N := by
  simp only [coh,add_zero,oneBody_trace]

theorem coh_gram (N : ℕ) (g β : ℝ) (w : Landscape L) :
    ∃ (ι : Type) (_ : Fintype ι) (v : Site L → ι → ℝ), ∀ x y,
      coh N g β w (y-x) = ∑ k, v x k * v y k := by
  obtain ⟨ι,t,v,h⟩ := oneBody_gram N g β w
  refine ⟨Site L × ι,inferInstance,fun x k => v (x+k.1) k.2,fun x y => ?_⟩
  rw [← coh_translate, Fintype.sum_prod_type]
  simp only [h]

theorem incoh_gram (N : ℕ) (g β : ℝ) (w : Landscape L) :
    ∃ (ι : Type) (_ : Fintype ι) (v : Site L → ι → ℝ), ∀ x y,
      2 * incoh N g β w (y-x) = ∑ k, (v y k-v x k)^2 := by
  obtain ⟨ι,t,v,h⟩ := coh_gram N g β w
  refine ⟨ι,t,v,fun x y => ?_⟩
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum]
  simp only [sq,← h,
    sub_self,coh_zero,incoh,coh_pair N g β w y x]
  ring

theorem incoh_nonneg (N : ℕ) (g β : ℝ) (w : Landscape L) (z : Site L) :
    0 ≤ incoh N g β w z := by
  obtain ⟨ι,t,v,h⟩ := incoh_gram N g β w
  have he := h 0 z
  rw [sub_zero] at he
  exact nonneg_of_mul_nonneg_right (he.symm ▸ (sum_nonneg fun i _ => sq_nonneg _)) (by norm_num : (0:ℝ)<2)

theorem coh_kinetic (N : ℕ) (g β : ℝ) (w : Landscape L) :
    meanK N g β w = 2 * ∑ j, incoh N g β w (step L j) := by
  change meanOp N g β w (freeK L N) = _
  rw [freeK,ext_zero,H]
  simp only [zero_mul,diagonal_zero,map_add,map_sub,map_zero,map_sum,dia,meanOp_T,map_smul,smul_eq_mul,
    meanOp_one,forward]
  simp only [incoh,coh,oneBody,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Axis,
    Fintype.card_fin,Nat.cast_ofNat,sum_add_distrib]
  ring

theorem incoh_nsmul (N : ℕ) (g β : ℝ) (w : Landscape L) (x : Site L) (n : ℕ) :
    incoh N g β w (n • x) ≤ (n:ℝ)^2 * incoh N g β w x := by
  obtain ⟨ι,t,v,h⟩ := incoh_gram N g β w
  have hh (u : Site L) := h u (u+x)
  simp only [add_sub_cancel_left] at hh
  have he := h 0 (n • x)
  rw [sub_zero] at he
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [he]
  apply (sum_le_sum fun k _ => show _ ≤ n * (∑ i ∈ range n,
      (v ((i:ℕ) • x + x) k - v (i • x) k)^2) by
    simpa only [zero_smul,succ_nsmul] using telescope (fun i => v (i • x) k) n).trans
  rw [← mul_sum,sum_comm]
  simp_rw [← hh,sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem incoh_three (N : ℕ) (g β : ℝ) (w : Landscape L) (x y z : Site L) :
    incoh N g β w (x+y+z) ≤
      3*(incoh N g β w x + incoh N g β w y + incoh N g β w z) := by
  obtain ⟨ι,t,v,h⟩ := incoh_gram N g β w
  have hh (u a : Site L) := h u (u+a)
  simp only [add_sub_cancel_left] at hh
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  rw [mul_left_comm (2:ℝ) 3, mul_add (2:ℝ),mul_add (2:ℝ),hh 0,hh 0,hh x,hh (x+y),
    zero_add,zero_add,← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun k _ => ?_
  generalize v 0 k = a
  generalize v x k = b
  generalize v (x+y) k = c
  generalize v (x+y+z) k = d
  nlinarith [sq_nonneg ((b-a)-(c-b)),sq_nonneg ((b-a)-(d-c)),sq_nonneg ((c-b)-(d-c))]

theorem incoh_single (N : ℕ) (g β : ℝ) (w : Landscape L) {n : ℕ} {x : Site L} (h : x ∈ cube L n) :
    incoh N g β w x ≤ 3/2 * n^2 * meanK N g β w := by
  let b := fun j => (x j).val • step L j
  have he : x = b 0 + b 1 + b 2 := by
    simpa only [Fin.sum_univ_three, b] using (sum_steps x).symm
  have ht : incoh N g β w x ≤ 3 * ∑ j, incoh N g β w (b j) := by
    rw [he,Fin.sum_univ_three]
    exact incoh_three _ _ _ _ _ _ _
  rw [coh_kinetic]
  apply ht.trans
  rw [show 3 / 2 * (n:ℝ)^2 * (2 * ∑ j, incoh N g β w (step L j)) =
      3 * ((n:ℝ)^2 * ∑ j, incoh N g β w (step L j)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  exact sum_le_sum fun j _ => (incoh_nsmul _ _ _ _ _ _).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr ((cube_mem _ _).mp h j).le) 2) (incoh_nonneg _ _ _ _ _))

theorem coh_box (N : ℕ) (g β : ℝ) (w : Landscape L)
    {n : ℕ} {x y : Site L} (hx : x ∈ cube L n) (hy : y ∈ cube L n) :
    N - 6*n^2*meanK N g β w ≤ coh N g β w (y-x) := by
  obtain ⟨ι,t,v,h⟩ := incoh_gram N g β w
  have hh : incoh N g β w (y-x) ≤ 2 * (incoh N g β w x + incoh N g β w y) := by
    have he (x) := h 0 x
    simp only [sub_zero] at he
    rw [mul_add, he, he]
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
    rw [h,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun k _ => ?_
    linarith only [sq_nonneg (v x k + v y k - 2*v 0 k)]
  unfold incoh at hh
  have ha := incoh_single N g β w hx
  have hb := incoh_single N g β w hy
  unfold incoh at ha hb
  linarith only [hh,ha,hb]

theorem coh_diff (N : ℕ) (g β : ℝ) (w : Landscape L) (z a : Site L) :
    2*coh N g β w z - coh N g β w (z+a) - coh N g β w (z-a) ≤
      2*incoh N g β w a := by
  obtain ⟨ι,t,v,h⟩ := coh_gram N g β w
  have he (x y) := (h x y).symm
  have hd (x y) : (∑ k, (v (x+a) k - v x k) * (v (y+a) k - v y k)) =
      2*coh N g β w (y-x) - coh N g β w (y-x+a) - coh N g β w (y-x-a) := by
    simp only [sub_mul,mul_sub,sum_sub_distrib,he,add_sub_add_right_eq_sub,
      show y - (x+a) = y-x-a by abel,show y+a-x = y-x+a by abel]
    ring
  have hx (x) : (∑ k, (v (x+a) k - v x k) * (v (x+a) k - v x k)) =
      2 * incoh N g β w a := by
    rw [hd,sub_self,zero_add,coh_zero,coh_pair N g β w a 0,sub_zero,incoh]
    ring
  have hu := hd 0 z
  rw [sub_zero] at hu
  rw [← hu]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  rw [two_mul (2*_)]
  nth_rw 1 [← hx 0]
  rw [← hx z, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun k _ => by
    linarith only [sq_nonneg ((v (0+a) k - v 0 k)-(v (z+a) k - v z k))]

theorem coh_K (N : ℕ) (g β : ℝ) (w : Landscape L) (z : Site L) :
    6*coh N g β w z -
      (∑ j, (coh N g β w (z+step L j) + coh N g β w (z-step L j))) ≤ meanK N g β w := by
  rw [coh_kinetic]
  have he := sum_le_sum (s := univ) fun j _ => coh_diff N g β w z (step L j)
  simp only [sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,Axis,
    Fintype.card_fin,Nat.cast_ofNat] at he
  rw [sum_add_distrib]
  linarith only [he]

end BH

end

/-!
## Normal ordering for the cost of a single-particle creation test
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def occupationMean (N : ℕ) (g β : ℝ) (w : Landscape L) (x : Site L) :=
  oneBody N g β w x x

def contactMean (N : ℕ) (g β : ℝ) (w : Landscape L) (x : Site L) :=
  testAvg (N := N) g β w (fun m => (occ m x : ℝ) * (occ m x - (1:ℝ)))

def moment (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :=
  testAvg (N := N) g β w (fun m => (occ m x : ℝ) * occ m y)

theorem moment_op (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :
    meanOp N g β w (hop N x x * hop N y y) = moment N g β w x y := by
  rw [number,number,diagonal_mul_diagonal]
  rfl

theorem moment_symm (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :
    moment N g β w x y = moment N g β w y x := by
  unfold moment
  simp only [mul_comm]

theorem occupationMean_pos (N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (w : Landscape L) (x : Site L) : 0 ≤ occupationMean N g β w x :=
  oneBody_nonneg N g hβ w x x

theorem occupationMean_sum (N : ℕ) (g β : ℝ) (w : Landscape L) :
    ∑ x, occupationMean N g β w x = N := oneBody_trace _ _ _ _

theorem contactMean_sum (N : ℕ) (g β : ℝ) (w : Landscape L) :
    ∑ x, contactMean N g β w x = 2 * testAvg g β w (@pairs L N) := by
  unfold contactMean
  simp_rw [testAvg_diag]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [← mul_sum,pairs,mul_left_comm,mul_div_cancel₀ _ two_ne_zero]

theorem sand_nonneg (g β : ℝ) (w : Landscape L) (x : Site L)
    (A : Matrix (Fock L N) (Fock L (N+1)) ℝ) :
    0 ≤ meanOp (N+1) g β w (Aᵀ * (hop N x x * A)) := by
  apply meanOp_pos
  intro v
  rw [← mulVec_mulVec,← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_transpose,number,dotProduct]
  refine sum_nonneg fun m _ => ?_
  rw [mulVec_diagonal,mul_left_comm,← sq]
  exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem reorder (N : ℕ) (x y z : Site L) :
    (ann N z)ᵀ * (hop N x x * ann N y) =
    hop (N+1) z y * hop (N+1) x x - sameSite y x • hop (N+1) z x := by
  rw [eq_sub_of_add_eq (ann_hop N x x y).symm,Matrix.mul_sub,
    ← Matrix.mul_assoc,Matrix.mul_smul,cre_ann,cre_ann]

theorem sand_cross (g β : ℝ) (w : Landscape L) (x y : Site L) :
    2 * meanOp (N+1) g β w ((ann N x)ᵀ * (hop N x x * ann N y)) ≤
    contactMean (N+1) g β w x +
      meanOp (N+1) g β w ((ann N y)ᵀ * (hop N x x * ann N y)) := by
  have h := sand_nonneg g β w x (ann N x - ann N y)
  have ht : meanOp (N+1) g β w ((ann N y)ᵀ * (hop N x x * ann N x)) =
      meanOp (N+1) g β w ((ann N x)ᵀ * (hop N x x * ann N y)) := by
    rw [← meanOp_T g β w ((ann N x)ᵀ * (hop N x x * ann N y)), transpose_mul,transpose_mul,
      transpose_transpose,hop_transpose,Matrix.mul_assoc]
  rw [transpose_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    map_sub,map_sub,map_sub,ht,ann_contact,meanOp_diag] at h
  unfold contactMean
  linarith only [h]

theorem sand_self (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 ≤ β) (w : Landscape L) (x y : Site L) :
    meanOp (N+1) g β w ((ann N y)ᵀ * (hop N x x * ann N y)) ≤
    moment (N+1) g β w x y := by
  rw [reorder,map_sub,map_smul,smul_eq_mul,moment_op,moment_symm]
  exact sub_le_self _ (mul_nonneg (same_nonneg _ _) (oneBody_nonneg _ _ hb _ _ _))

theorem contact_test (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 ≤ β) (w : Landscape L) (x y : Site L) :
    meanOp (N+1) g β w (ann (N+1) y * (hop (N+1) x x * ann (N+1) x)ᵀ) ≤
      (contactMean (N+1) g β w x + moment (N+1) g β w x y) / 2 +
      2 * sameSite y x * occupationMean (N+1) g β w x := by
  have h := (sand_cross (N := N) g β w x y).trans
    (add_le_add le_rfl (sand_self N g hb w x y))
  rw [reorder,map_sub,map_smul,smul_eq_mul] at h
  rw [preceding,map_add,map_smul,smul_eq_mul,occupationMean,oneBody]
  linarith only [h]

def offer (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :=
  oneBody N g β w x y + sameSite y x

theorem offer_eq (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :
    meanOp N g β w (ann N y * (ann N x)ᵀ) = offer N g β w x y := by
  rw [ann_cre,map_add,map_smul,smul_eq_mul,meanOp_one,mul_one]
  rfl

theorem offer_nonneg (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 ≤ β) (w : Landscape L) (x y : Site L) :
    0 ≤ offer N g β w x y := add_nonneg (oneBody_nonneg _ _ hb _ _ _) (same_nonneg _ _)

def oneCost (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :=
  meanOp N g β w (ann N y * (changeOne N g w x)ᵀ)

def edgeValue (u : Orb L) (x y : Site L) :=
  6 * u x y - ∑ j, (u (x+step L j) y + u (x-step L j) y)

def offered (N : ℕ) (g β : ℝ) (w : Landscape L) : Orb L := Matrix.of (offer N g β w)

theorem oneCost_bound (N : ℕ) {g β d : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ β)
    (w : Landscape L) (hw : ∀ z, w z ≤ d) (x y : Site L) :
    oneCost (N+1) g β w x y ≤
      edgeValue (offered (N+1) g β w) x y + d * offer (N+1) g β w x y +
      g * ((contactMean (N+1) g β w x + moment (N+1) g β w x y) / 2 +
      2 * sameSite y x * occupationMean (N+1) g β w x) := by
  have h := mul_le_mul_of_nonneg_left (contact_test N g hb w x y) hg
  have hu := mul_le_mul_of_nonneg_right (hw x) (offer_nonneg (N+1) g hb w x y)
  simp only [oneCost,change_eq,transpose_sub, transpose_add,transpose_smul,transpose_sum,
    Matrix.mul_sub, Matrix.mul_add,Matrix.mul_sum, Matrix.mul_smul,map_sub,map_add,map_sum,map_smul,
    smul_eq_mul,offer_eq,edgeValue,offered,Matrix.of_apply]
  linarith only [h,hu]

end BH

end

/-!
## Boundary cost and mass of the sharp cube probe averaged over translations
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

variable {n : ℕ}

theorem line_card (hl : n ≤ L+3) :
    (univ.filter fun x : ZMod (L+3) => x.val < n).card = n := by
  have he : (univ.filter fun x : ZMod (L+3) => x.val < n) =
      (range n).image (fun k : ℕ => (k : ZMod (L+3))) := by
    ext x
    rw [mem_filter,mem_image]
    constructor
    · exact fun h => ⟨x.val,mem_range.mpr h.2,ZMod.natCast_zmod_val x⟩
    rintro ⟨k,hk,rfl⟩
    rw [ZMod.val_natCast_of_lt ((mem_range.mp hk).trans_le hl)]
    exact ⟨mem_univ _,mem_range.mp hk⟩
  rw [he, card_image_of_injOn,card_range]
  intro a ha b hb he
  simpa [ZMod.val_natCast_of_lt ((mem_range.mp ha).trans_le hl),
    ZMod.val_natCast_of_lt ((mem_range.mp hb).trans_le hl)] using congrArg ZMod.val he

theorem face_card (hl : n ≤ L+3) (j : Axis) {r : ℕ} (hr : r < n) :
    ((cube L n).filter fun x => (x j).val = r).card = n^2 := by
  let D := fun k : Axis => if k = j then {(r : ZMod (L+3))} else
    (univ.filter fun x : ZMod (L+3) => x.val < n)
  have he : ((cube L n).filter fun x => (x j).val = r) =
      Fintype.piFinset (δ := fun _ => ZMod (L+3)) D := by
    ext x
    rw [mem_filter,cube_mem, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hx,hj⟩ k
      by_cases hk : k = j
      · simp only [D,hk,ite_true,mem_singleton]
        exact ZMod.val_injective _ (hj.trans (ZMod.val_natCast_of_lt (hr.trans_le hl)).symm)
      simp [D,hk,hx]
    intro h
    have hj : (x j).val = r := by
      have hx : x j = r := by simpa [D] using h j
      rw [hx,ZMod.val_natCast_of_lt (hr.trans_le hl)]
    refine ⟨fun k => ?_,hj⟩
    by_cases hk : k = j
    · rw [hk,hj]; exact hr
    simpa [D,hk] using h k
  rw [he,Fintype.card_piFinset,← prod_erase_mul _ _ (mem_univ j)]
  have h (k) (hk : k ∈ univ.erase j) : (D k).card = n := by
    rw [show D k = _ from ite_eq_right (mem_erase.mp hk).1]
    exact line_card hl
  rw [prod_congr rfl h,prod_const,card_erase_of_mem (mem_univ j)]
  simp [D,Axis]

def vacuum (L : ℕ) : Orb L := Matrix.of fun x y => sameSite y x

theorem vacuum_sum (x : Site L) (n : ℕ) :
    ∑ y ∈ cube L n, vacuum L x y = if x ∈ cube L n then 1 else 0 := by
  simp [vacuum,sameSite]

theorem face_count (hl : n ≤ L+3) (j : Axis) {r : ℕ} (hr : r < n) :
    (∑ x ∈ cube L n, if (x j).val = r then (1:ℝ) else 0) = n^2 := by
  rw [← sum_filter,sum_const,face_card hl j hr,nsmul_eq_mul,Nat.cast_pow,mul_one]

theorem vacuum_axis (hl : n ≤ L+3) (j : Axis) {x : Site L} (hx : x ∈ cube L n) :
    2 - ((if x+step L j ∈ cube L n then 1 else 0) + (if x-step L j ∈ cube L n then 1 else 0)) ≤
    ((if (x j).val = n-1 then 1 else 0) + (if (x j).val = 0 then 1 else 0) : ℝ) := by
  have ha := (cube_mem _ _).mp hx j
  have hf : (x j).val ≠ n-1 → x+step L j ∈ cube L n :=
    fun hh => (step_forward hl (j := j) (x := x) ⟨hx,by omega⟩).1
  have hb : (x j).val ≠ 0 → x-step L j ∈ cube L n := fun hh => (step_back hx (j := j)
    (Nat.pos_of_ne_zero hh)).1.1
  split_ifs <;> norm_num <;> grind

theorem vacuum_row (hl : n ≤ L+3) {x : Site L} (hx : x ∈ cube L n) :
    (∑ y ∈ cube L n, edgeValue (vacuum L) x y) ≤
      ∑ j, ((if (x j).val = n-1 then 1 else 0) + (if (x j).val = 0 then 1 else 0)) := by
  have hh := sum_le_sum (s := univ) fun j _ => vacuum_axis hl j hx
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Axis,Fintype.card_fin,
    Nat.cast_ofNat] at hh
  rw [show (3:ℝ)*2 = 6 by norm_num] at hh
  simp only [edgeValue,sum_sub_distrib,← mul_sum,vacuum_sum,ite_eq_left hx,mul_one]
  rw [sum_comm]
  simpa only [sum_add_distrib,vacuum_sum] using hh

theorem vacuum_surface (hn : 0 < n) (hl : n ≤ L+3) :
    (∑ x ∈ cube L n, ∑ y ∈ cube L n, edgeValue (vacuum L) x y) ≤ 6 * n^2 := by
  apply (sum_le_sum fun _ hx => vacuum_row hl hx).trans
  rw [sum_comm]
  simp only [sum_add_distrib,face_count hl _ hn,face_count hl _ (show n-1<n by omega),
    sum_const,card_univ,nsmul_eq_mul,Axis,Fintype.card_fin,Nat.cast_ofNat]
  linarith

def sweep (n : ℕ) (F : Site L → Site L → ℝ) :=
  ∑ x ∈ cube L n, ∑ y ∈ cube L n, ∑ a, F (x+a) (y+a)

theorem sweep_translate (n : ℕ) (F : Site L → Site L → ℝ) :
    sweep n F = ∑ a, ∑ x ∈ cube L n, ∑ y ∈ cube L n, F (x+a) (y+a) := by
  unfold sweep
  rw [sum_comm (s := univ)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem sweep_vacuum {n : ℕ} (hl : n ≤ L+3) :
    sweep n (fun x y : Site L => sameSite y x) = n^3 * volume L := by
  rw [sweep_translate]
  simp only [sameSite,add_left_inj,sum_ite_eq']
  have he (x : Site L) (hx : x ∈ cube L n) : (if x ∈ cube L n then (1:ℝ) else 0) = 1 :=
    ite_eq_left hx
  simp_rw [sum_congr rfl he]
  rw [sum_const, sum_const,nsmul_eq_mul,nsmul_eq_mul,cube_card hl,
    Nat.cast_pow,mul_one,card_univ,mul_comm]
  rfl

theorem sweep_coh (N : ℕ) (g β : ℝ) (w : Landscape L) {n : ℕ} (hl : n ≤ L+3) :
    n^6 * (N - 6*n^2*meanK N g β w) ≤ sweep n (oneBody N g β w) ∧
    sweep n (oneBody N g β w) ≤ n^6 * N := by
  have he (r : ℝ) :
      (∑ _x ∈ cube L n, ∑ _y ∈ cube L n, r) = (n:ℝ)^6 * r := by
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,cube_card hl,Nat.cast_pow]
    ring
  rw [← he, ← he, sweep]
  simp_rw [coh_translate]
  exact ⟨sum_le_sum fun x hx => sum_le_sum fun y hy => coh_box N g β w hx hy,
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => sub_nonneg.mp (incoh_nonneg _ _ _ _ _)⟩

theorem sweep_offer (N : ℕ) (g β : ℝ) (w : Landscape L) {n : ℕ} (hl : n ≤ L+3) :
    n^6 * (N - 6*n^2*meanK N g β w) + n^3 * volume L ≤ sweep n (offer N g β w) := by
  have he := add_le_add_left (sweep_coh N g β w hl).1 ((n:ℝ)^3*volume L)
  rw [← sweep_vacuum hl] at he ⊢
  simpa only [sweep,offer,sum_add_distrib] using he

theorem edge_translated (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :
    (∑ a, edgeValue (offered N g β w) (x+a) (y+a)) ≤
    meanK N g β w + volume L * edgeValue (vacuum L) x y := by
  have hs (x y : Site L) : ∑ a, offered N g β w (x+a) (y+a) =
  coh N g β w (y-x) + volume L * vacuum L x y := by
    simp only [offered,of_apply,offer,sum_add_distrib,coh_translate,vacuum,sameSite,
  add_left_inj,sum_const,nsmul_eq_mul,card_univ,volume]
  simp only [edgeValue,sum_sub_distrib,← mul_sum]
  rw [sum_comm]
  have hh (j : Axis) (a : Site L) : x+a-step L j = x-step L j+a := by abel
  have he (j : Axis) : y-(x+step L j) = y-x-step L j := by abel
  have he' (j : Axis) : y-(x-step L j) = y-x+step L j := by abel
  simp only [add_right_comm x _ (step L _),hh,sum_add_distrib,hs,he,he',← mul_sum]
  have hk := coh_K N g β w (y-x)
  rw [sum_add_distrib] at hk
  linarith only [hk]

theorem sweep_kinetic (N : ℕ) (g β : ℝ) (w : Landscape L)
    {n : ℕ} (hn : 0 < n) (hl : n ≤ L+3) :
    sweep n (edgeValue (offered N g β w)) ≤
    n^6 * meanK N g β w + 6*n^2*volume L := by
  apply (sum_le_sum fun x _ => sum_le_sum fun y _ => edge_translated N g β w x y).trans
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,cube_card hl,Nat.cast_pow]
  linarith only [mul_le_mul_of_nonneg_left (vacuum_surface hn hl) (volume_pos L).le]

end BH

end

/-!
## Resolving the Neumann energy by local particle number
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def byCount (n : ℕ) (r : ℝ) (f : Field L N) : Field L N :=
  fun X => if localN (cube L n) X = r then f X else 0

def counts (L N n : ℕ) := univ.image (localN (N := N) (cube L n))

theorem count_mem (n : ℕ) (X : Labels L N) : localN (cube L n) X ∈ counts L N n :=
  mem_image_of_mem _ (mem_univ X)

theorem byCount_fixed (n : ℕ) (r : ℝ) (f : Field L N) (X : Labels L N)
    (h : byCount n r f X ≠ 0) : localN (cube L n) X = r :=
  by_contra fun h' => h (ite_eq_right h')

theorem byCount_diag (n : ℕ) (v f : Field L N) :
    ∑ r ∈ counts L N n, ∑ X, v X * byCount n r f X ^ 2 = ∑ X, v X * f X ^ 2 := by
  rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  rw [sum_eq_single_of_mem _ (count_mem n X)]
  · simp [byCount]
  intro r _ hr
  simp [byCount,Ne.symm hr]

theorem localN_move {n : ℕ} (hl : n ≤ L+3) {j : Axis} {i : Fin N} {X : Labels L N}
    (h : internalEdge n j (X i)) :
    localN (cube L n) (X + delta i j) = localN (cube L n) X := by
  rw [localN_sum,localN_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k = i
  · simp [hk,delta,h.1,(step_forward hl h).1]
  simp [delta,hk]

theorem byCount_grad {n : ℕ} (hl : n ≤ L+3) (j : Axis) (i : Fin N) (f : Field L N) :
    ∑ r ∈ counts L N n, localGrad n j i (byCount n r f) = localGrad n j i f := by
  unfold localGrad
  rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  by_cases h : internalEdge n j (X i)
  · rw [sum_eq_single_of_mem _ (count_mem n X)]
    · simp [byCount,localN_move hl h,h]
    intro r _ hr
    simp [byCount,localN_move hl h,h, Ne.symm hr]
  simp [h]

theorem byCount_form {n : ℕ} (hl : n ≤ L+3) (f : Field L N) :
    ∑ r ∈ counts L N n, secondForm (boxLap L n) (byCount n r f) =
    secondForm (boxLap L n) f := by
  simp only [second_boxLap]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp only [byCount_grad hl]

def secondCount (n : ℕ) (f : Field L N) := ∑ X, localN (cube L n) X ^ 2 * f X ^ 2

def cubicCost (g : ℝ) (n : ℕ) (f : Field L N) :=
  g * boxPairs (cube L n) f + (3/2) * secondForm (boxLap L n) f

theorem byCount_cost (g : ℝ) {n : ℕ} (hl : n ≤ L+3) (f : Field L N) :
    ∑ r ∈ counts L N n, cubicCost g n (byCount n r f) = cubicCost g n f := by
  simp only [cubicCost,sum_add_distrib,← mul_sum,byCount_form hl,boxPairs,byCount_diag]

theorem byCount_identity (n : ℕ) (f : Field L N) :
    ∑ r ∈ counts L N n, secondCount n (byCount n r f) = secondCount n f :=
  byCount_diag n (fun X => localN (cube L n) X ^ 2) f

def FixedNumber (n : ℕ) (r : ℝ) (f : Field L N) : Prop :=
  ∀ X, f X ≠ 0 → localN (cube L n) X = r

theorem FixedNumber.first {n : ℕ} {r : ℝ} {f : Field L N} (h : FixedNumber n r f) :
    boxMass (cube L n) f = r * BH.mass f := by
  rw [boxMass,BH.mass,mul_sum]
  refine sum_congr rfl fun X _ => ?_
  by_cases ht : f X = 0
  · simp [ht]
  rw [h X ht]

theorem FixedNumber.second {n : ℕ} {r : ℝ} {f : Field L N} (h : FixedNumber n r f) :
    secondCount n f = r^2 * mass f := by
  rw [secondCount,mass,mul_sum]
  refine sum_congr rfl fun X _ => ?_
  by_cases ht : f X = 0
  · simp [ht]
  rw [h X ht]

def Quad (L N n : ℕ) (g a : ℝ) := ∀ f : Field L N,
  g * (a * secondCount n f - boxMass (cube L n) f) ≤ (n:ℝ)^3 * cubicCost g n f

theorem quad_of_fixed {n : ℕ} (hl : n ≤ L+3) {g a : ℝ}
    (h : ∀ r : ℝ, 0 ≤ r → ∀ f : Field L N, FixedNumber n r f →
      g * (a * r^2 - r) * mass f ≤ (n:ℝ)^3 * cubicCost g n f) : Quad L N n g a := by
  intro f
  have he (r) (hr : r ∈ counts L N n) :
      g * (a * secondCount n (byCount n r f) - boxMass (cube L n) (byCount n r f)) ≤
      (n:ℝ)^3 * cubicCost g n (byCount n r f) := by
    have hf : FixedNumber n r (byCount n r f) := byCount_fixed n r f
    have hn : 0 ≤ r := by
      obtain ⟨X,_,rfl⟩ := mem_image.mp hr
      exact localN_nonneg _ _
    rw [hf.second,hf.first,← mul_assoc a,← sub_mul,← mul_assoc]
    exact h r hn _ hf
  have hh := sum_le_sum he
  rw [← mul_sum,sum_sub_distrib,← mul_sum,← mul_sum,byCount_identity,byCount_cost _ hl] at hh
  simp only [boxMass, byCount_diag] at hh
  exact hh

theorem pairs_local_nonneg (Q : Finset (Site L)) (X : Labels L N) : 0 ≤ localPairs Q X := by
  refine sum_nonneg fun x _ => ?_
  unfold pop
  rcases Nat.eq_zero_or_pos (occ (pack X) x) with h|h
  · simp [h]
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast h))

theorem cubic_nonneg {g : ℝ} (hg : 0 ≤ g) (n : ℕ) (f : Field L N) : 0 ≤ cubicCost g n f := by
  rw [cubicCost,second_boxLap]
  refine add_nonneg (mul_nonneg hg (sum_nonneg fun X _ =>
    mul_nonneg (pairs_local_nonneg _ X) (sq_nonneg _))) (mul_nonneg (by norm_num) ?_)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split <;> first | exact le_rfl | exact sq_nonneg _

theorem small_number {g r : ℝ} (hg : 0 < g) (hg' : g ≤ 1/2^24)
    {n : ℕ} (hn : 0 < n) (hl : n ≤ L+3) (hr : 0 ≤ r)
    (ht : 4*g*r ≤ n) {f : Field L N} (hf : FixedNumber n r f) :
    g * ((1 - 2*g) * r^2 - r) * mass f ≤ (n:ℝ)^3 * cubicCost g n f := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero,zero_mul]
    exact mul_nonneg (by positivity) (cubic_nonneg hg.le _ _)
  let b := neumann L n hn hl
  have hgap (x) (hx : x ∈ (cube L n).erase b.z) :
      8*g*(2*r) ≤ (cube L n).card * b.e x := by
    rw [cube_card hl,Nat.cast_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (gap_box (n := n) (show x ∈ (cube L n).erase 0 from hx)) (by positivity))
    rw [show (n:ℝ)^3 * (4/n^2) = 4*n by field_simp]
    linarith only [ht]
  have hi : g / (cube L n).card * invTrace b ≤ 2 * g := by
    rw [cube_card hl, Nat.cast_pow]
    apply (mul_le_mul_of_nonneg_left (invTrace_cube L n hn hl)
      (div_nonneg hg.le (by positivity))).trans
    field_simp
    norm_num
  have ha := tangent b (by positivity : 0 < 2*r) hg hgap (hi.trans (by linarith)) f
  rw [hf.first,show 2*r / 2 = r by ring,cube_card hl,Nat.cast_pow] at ha
  rw [cube_card hl,Nat.cast_pow] at hi
  unfold cubicCost
  have hm : 0 ≤ mass f := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [ha, mul_le_mul_of_nonneg_right hi
    (show 0 ≤ g * r^2 * mass f by positivity)]

end BH

end

/-!
## A uniform quadratic contact bound on dyadic Neumann cubes
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

abbrev Octant := Axis → Bool

theorem octants_card : Fintype.card Octant = 8 := by simp [Octant,Axis]

def offset (L n : ℕ) (o : Octant) : Site L := fun j => if o j then n else 0

variable {n : ℕ}

theorem offset_val (hl : 2*n ≤ L+3) (o : Octant) (j : Axis) :
    (offset L n o j).val = if o j then n else 0 := by
  unfold offset
  split
  · exact ZMod.val_natCast_of_lt (by omega)
  simp

theorem join_oct (hl : 2*n ≤ L+3) {x : Site L} (hx : x ∈ cube L n)
    (o : Octant) (j : Axis) :
    ((x+offset L n o) j).val = (x j).val + (if o j then n else 0) := by
  rw [Pi.add_apply,← offset_val hl,ZMod.val_add_of_lt]
  rw [offset_val hl]
  have := (cube_mem _ _).mp hx j
  split <;> omega

theorem join_mem (hl : 2*n ≤ L+3) {x : Site L} (hx : x ∈ cube L n) (o : Octant) :
    x+offset L n o ∈ cube L (2*n) := by
  rw [cube_mem]
  intro j
  rw [join_oct hl hx]
  have := (cube_mem _ _).mp hx j
  split <;> omega

theorem join_edge (hl : 2*n ≤ L+3) {x : Site L} {j : Axis} (hx : internalEdge n j x)
    (o : Octant) : internalEdge (2*n) j (x+offset L n o) := by
  refine ⟨join_mem hl hx.1 o,?_⟩
  rw [join_oct hl hx.1]
  have := hx.2
  split <;> omega

theorem join_inj (hl : 2*n ≤ L+3) {x y : Site L} (hx : x ∈ cube L n) (hy : y ∈ cube L n)
    {o p : Octant} (he : x + offset L n o = y + offset L n p) : o = p := by
  funext j
  have ha := (cube_mem _ _).mp hx j
  have hb := (cube_mem _ _).mp hy j
  have hh := join_oct hl hx o j
  rw [he,join_oct hl hy] at hh
  cases h : o j <;> cases k : p j <;> simp [h,k] at hh ⊢ <;> omega

theorem oct_sum (hl : 2*n ≤ L+3) (F : Site L → ℝ) :
    ∑ o : Octant, ∑ x ∈ cube L n, F (x+offset L n o) = ∑ x ∈ cube L (2*n), F x := by
  let S : Finset (Octant × Site L) := univ ×ˢ cube L n
  let b := fun u : Octant × Site L => u.2 + offset L n u.1
  have hi : Set.InjOn b S := by
    intro a ha c hc he
    have h := join_inj hl (mem_product.mp ha).2 (mem_product.mp hc).2
      (o := a.1) (p := c.1) he
    unfold b at he
    rw [h] at he
    exact Prod.ext h (add_right_cancel he)
  have hf : S.image b = cube L (2*n) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact join_mem hl (mem_product.mp hu).2 _
    rw [card_image_of_injOn hi, cube_card hl]
    unfold S
    rw [card_product,card_univ,octants_card,cube_card (by omega : n ≤ L+3)]
    exact le_of_eq (by ring)
  rw [← hf, sum_image hi, sum_product]

theorem oct_local (hl : 2*n ≤ L+3) (X : Labels L N) :
    ∑ o : Octant, localN (cube L n) (X - fun _ => offset L n o) =
      localN (cube L (2*n)) X := by
  simp only [localN, moved_pop]
  exact oct_sum hl (pop X)

theorem oct_pairs (hl : 2*n ≤ L+3) (X : Labels L N) :
    ∑ o : Octant, localPairs (cube L n) (X - fun _ => offset L n o) =
      localPairs (cube L (2*n)) X := by
  simp only [localPairs,moved_pop]
  exact oct_sum hl (fun x => pop X x * (pop X x - 1))

theorem oct_mass (hl : 2*n ≤ L+3) (f : Field L N) :
    ∑ o, boxMass (cube L n) (moved f (offset L n o)) = boxMass (cube L (2*n)) f := by
  simp only [boxMass,moved_sum]
  rw [sum_comm]
  simp only [← sum_mul,oct_local hl]

theorem oct_contact (hl : 2*n ≤ L+3) (f : Field L N) :
    ∑ o, boxPairs (cube L n) (moved f (offset L n o)) = boxPairs (cube L (2*n)) f := by
  simp only [boxPairs,moved_sum]
  rw [sum_comm]
  simp only [← sum_mul,oct_pairs hl]

theorem oct_second (hl : 2*n ≤ L+3) (f : Field L N) :
    secondCount (2*n) f ≤ 8 * ∑ o, secondCount n (moved f (offset L n o)) := by
  simp only [secondCount,moved_sum]
  rw [sum_comm (s := (univ : Finset Octant)),mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [← sum_mul,← mul_assoc, ← oct_local hl]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [one_mul,one_pow, sum_const, card_univ, octants_card, nsmul_eq_mul, Nat.cast_ofNat,
    mul_one] using sum_mul_sq_le_sq_mul_sq (univ : Finset Octant)
      (fun _ => (1:ℝ)) (fun o => localN (cube L n) (X - fun _ => offset L n o))

theorem oct_edge (hl : 2*n ≤ L+3) (x : Site L) (j : Axis) {v : ℝ} (hv : 0 ≤ v) :
    (∑ o, if internalEdge n j (x-offset L n o) then v else 0) ≤
      if internalEdge (2*n) j x then v else 0 := by
  by_cases he : ∃ o, internalEdge n j (x-offset L n o)
  · obtain ⟨o,ho⟩ := he
    have ht := join_edge hl ho o
    rw [sub_add_cancel] at ht
    rw [Fintype.sum_eq_single o,ite_eq_left ho,ite_eq_left ht]
    intro p hp
    refine ite_eq_right fun he => hp ?_
    exact join_inj hl he.1 ho.1 (by rw [sub_add_cancel,sub_add_cancel])
  push Not at he
  simp only [he,ite_false,sum_const_zero]
  split <;> first | exact le_rfl | exact hv

theorem oct_localGrad (hl : 2*n ≤ L+3) (j : Axis) (i : Fin N) (f : Field L N) :
    (∑ o, localGrad n j i (moved f (offset L n o))) ≤ localGrad (2*n) j i f := by
  have he (x : Site L) : localGrad n j i (moved f x) =
      ∑ Y, if internalEdge n j (Y i - x) then (f (Y + delta i j) - f Y)^2 else 0 := by
    rw [localGrad, ← sum_back _ (fun _ => x)]
    refine sum_congr rfl fun Y _ => ?_
    simp only [moved, Pi.sub_apply, sub_add_cancel]
    rw [add_right_comm (Y - fun _ => x) (delta i j), sub_add_cancel]
  simp_rw [he]
  rw [sum_comm]
  exact sum_le_sum fun X _ => oct_edge hl (X i) j (sq_nonneg _)

theorem oct_cost (hl : 2*n ≤ L+3) (g : ℝ) (f : Field L N) :
    (∑ o, cubicCost g n (moved f (offset L n o))) ≤ cubicCost g (2*n) f := by
  simp only [cubicCost,sum_add_distrib, ← mul_sum, oct_contact hl,second_boxLap]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun i _ => oct_localGrad hl j i f

theorem one_cube (L : ℕ) : cube L 1 = {0} := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rw [mem_singleton]
    funext j
    apply ZMod.val_injective
    have := (cube_mem _ _).mp hx j
    simpa using Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ this)
  rw [card_singleton,cube_card (by omega : 1 ≤ L+3)]
  simp

theorem quad_one (L N : ℕ) {g a : ℝ} (hg : 0 ≤ g) (ha : a ≤ 1) : Quad L N 1 g a := by
  intro f
  rw [Nat.cast_one,one_pow,one_mul,cubicCost]
  have hh : 0 ≤ secondForm (boxLap L 1) f := by
    rw [second_boxLap]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
      split <;> first | exact le_rfl | exact sq_nonneg _
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) hh)
  apply mul_le_mul_of_nonneg_left _ hg
  simp only [secondCount,boxMass,boxPairs,localPairs,localN,one_cube,sum_singleton,
    mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun X _ => ?_
  linarith only [mul_le_mul_of_nonneg_right ha
    (mul_nonneg (sq_nonneg (pop X 0)) (sq_nonneg (f X)))]

def dyadCoeff (n : ℕ) (g : ℝ) := 1-30*g+28*g/n

theorem dyadCoeff_bounds {g : ℝ} (hg : 0 < g) (hn : 0 < n) :
    1-30*g ≤ dyadCoeff n g ∧ dyadCoeff n g ≤ 1-2*g := by
  unfold dyadCoeff
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  have hc : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [div_le_self (show 0 ≤ 28*g by positivity) hc]

theorem quad_double {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/2^24)
    (hn : 0 < n) (hl : 2*n ≤ L+3) (h : Quad L N n g (dyadCoeff n g)) :
    Quad L N (2*n) g (dyadCoeff (2*n) g) := by
  apply quad_of_fixed hl
  intro r hr f hf
  rcases le_total (4*g*r) ((2*n:ℕ) : ℝ) with ht|ht
  · apply le_trans _ (small_number hg hg' (by positivity) hl hr ht hf)
    have hc := (dyadCoeff_bounds hg (by positivity : 0 < 2*n)).2
    have hm : 0 ≤ mass f := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ g*r^2*mass f by positivity)]
  have hb : g * (dyadCoeff n g * r^2 - 8*r) * mass f ≤
      ((2*n:ℕ):ℝ)^3 * cubicCost g (2*n) f := by
    have ha : 0 ≤ dyadCoeff n g := (show 0 ≤ 1-30*g by linarith).trans (dyadCoeff_bounds hg hn).1
    have hh := sum_le_sum (s := univ) fun o _ => h (moved f (offset L n o))
    rw [← mul_sum,sum_sub_distrib,← mul_sum,oct_mass hl,← mul_sum,hf.first] at hh
    have hx := hh.trans (mul_le_mul_of_nonneg_left (oct_cost hl g f) (by positivity))
    have he := mul_le_mul_of_nonneg_left (oct_second hl f) (mul_nonneg hg.le ha)
    rw [hf.second] at he
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [he,hx]
  apply le_trans _ hb
  have hm : 0 ≤ mass f := sum_nonneg fun _ _ => sq_nonneg _
  apply mul_le_mul_of_nonneg_right _ hm
  apply mul_le_mul_of_nonneg_left _ hg.le
  have he : dyadCoeff n g - dyadCoeff (2*n) g = 28*g/(2*n) := by
    simp only [dyadCoeff,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  have hh : 7 ≤ (dyadCoeff n g - dyadCoeff (2*n) g)*r := by
    rw [he,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    rw [Nat.cast_mul,Nat.cast_ofNat] at ht
    linarith only [ht]
  linarith only [mul_le_mul_of_nonneg_right hh hr]

theorem quad_dyadic_wide (N : ℕ) {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/2^24)
    (k : ℕ) (hl : 2^k ≤ L+3) : Quad L N (2^k) g (dyadCoeff (2^k) g) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact quad_one _ _ hg.le ((dyadCoeff_bounds hg (by decide : 0 < 1)).2.trans (by linarith))
  | succ k ih =>
    rw [pow_succ'] at hl ⊢
    exact quad_double hg hg' (by positivity) hl (ih (by omega))

theorem quad_dyadic (N : ℕ) {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/2^26)
    (k : ℕ) (hl : 2^k ≤ L+3) : Quad L N (2^k) g (dyadCoeff (2^k) g) :=
  quad_dyadic_wide N hg (by linarith) k hl

end BH

end

/-!
## Local second moments and the translated interaction cost
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem moved_second (n : ℕ) (f : Field L N) (a : Site L) :
    secondCount n (moved f a) =
      ∑ x ∈ cube L n, ∑ y ∈ cube L n, ∑ X,
        ((occ (pack X) (x+a) : ℝ) * occ (pack X) (y+a)) * f X ^ 2 := by
  unfold secondCount
  rw [moved_sum f (fun X => localN (cube L n) X ^ 2)]
  simp only [localN,moved_pop, sq (∑ x ∈ _, _), sum_mul, mul_sum]
  simp only [pop]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun X _ => by rw [mul_comm (↑(occ (pack X) _) : ℝ)]

theorem sweep_moment (N : ℕ) (g β : ℝ) (w : Landscape L) (n : ℕ) :
    total (extH N g w) β * sweep n (moment N g β w) =
    ∑ m : Fock L N, ∑ a, secondCount n (moved (halfCol g β w m) a) := by
  rw [sweep_translate, sum_comm (s := (univ : Finset (Fock L N)))]
  simp only [moved_second,moment,mul_sum,testAvg_eq]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s := (univ : Finset (Fock L N)))]
  exact sum_congr rfl fun _ _ => sum_comm

theorem shifted_quad {g a : ℝ} {n : ℕ} (hl : n ≤ L+3) (hq : Quad L N n g a)
    (f : Field L N) :
    a * g * (∑ x, secondCount n (moved f x)) ≤
    n^6 * (2*g * (∑ X, pairs (pack X) * f X ^ 2) + 3/2 * ∑ j, grad f j) +
    n^3 * g * N * mass f := by
  have h := sum_le_sum (s := univ) fun x _ => hq (moved f x)
  simp only [← mul_sum,sum_sub_distrib,moved_boxMass,cubicCost,sum_add_distrib,
    moved_boxPairs,cube_card hl,Nat.cast_pow] at h
  have hk := boxKinetic_cube N n f
  rw [cube_card hl,Nat.cast_pow] at hk
  linarith only [h, mul_le_mul_of_nonneg_left hk (show 0 ≤ (n:ℝ)^3 by positivity)]

theorem sweep_quad (N : ℕ) {g a : ℝ} {n : ℕ} (hl : n ≤ L+3)
    (hq : Quad L N n g a) (β : ℝ) (w : Landscape L) :
    a * g * sweep n (moment N g β w) ≤
    n^6 * (2*g * testAvg g β w (@pairs L N) + 3/2 * meanK N g β w) +
    n^3 * g * N := by
  have hh := sum_le_sum (s := univ) fun m _ => shifted_quad hl hq (halfCol g β w m)
  simp only [sum_add_distrib,← mul_sum,halfCol_mass,← meanK_trace,← sweep_moment,
    ← testAvg_eq g β w (@pairs L N)] at hh
  apply le_of_mul_le_mul_left _ (total_pos (ext_symm N g w) β)
  linarith only [hh]

theorem sweep_moment_bound (N : ℕ) {g β : ℝ} (hg : 0 < g) (hg' : g ≤ 1/2^26)
    (hb : 0 ≤ β) (w : Landscape L) {k : ℕ} (hl : 2^k ≤ L+3) :
    (1 - 30*g) * g * sweep (2^k) (moment N g β w) ≤
    ((2^k:ℕ):ℝ)^6 * (2*g * testAvg g β w (@pairs L N) + 3/2 * meanK N g β w) +
    ((2^k:ℕ):ℝ)^3 * g * N := by
  apply le_trans _ (sweep_quad N hl (quad_dyadic N hg hg' k hl) β w)
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (dyadCoeff_bounds hg (pow_pos (by decide : 0 < (2:ℕ)) k)).1 hg.le)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    testAvg_nonneg N g hb w _ fun _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem sweep_plain {n : ℕ} (hl : n ≤ L+3) (f : Site L → ℝ) :
    sweep n (fun x _ => f x) = n^6 * ∑ x, f x := by
  have he (x : Site L) : ∑ a, f (x+a) = ∑ a, f a := Equiv.sum_comp (Equiv.addLeft x) f
  simp only [sweep,he,sum_const,nsmul_eq_mul,cube_card hl,Nat.cast_pow]
  ring

theorem sweep_same {n : ℕ} (hl : n ≤ L+3) (f : Site L → ℝ) :
    sweep n (fun x y => sameSite y x * f x) = n^3 * ∑ x, f x := by
  have he (x : Site L) : ∑ a, f (x+a) = ∑ a, f a := Equiv.sum_comp (Equiv.addLeft x) f
  simp only [sweep,sameSite,add_left_inj,← mul_sum,he,← sum_mul,sum_ite_eq']
  have hi (x : Site L) (hx : x ∈ cube L n) :
      (if x ∈ cube L n then (1:ℝ) else 0) = 1 := ite_eq_left hx
  rw [sum_congr rfl hi,sum_const,nsmul_eq_mul,cube_card hl,Nat.cast_pow,mul_one]

theorem sweep_cost {g β d : ℝ} (hN : 0 < N) (hg : 0 ≤ g) (hb : 0 ≤ β)
    (w : Landscape L) (hw : ∀ z, w z ≤ d) {n : ℕ} (hn : 0 < n) (hl : n ≤ L+3) :
    sweep n (oneCost N g β w) ≤
      n^6 * (meanK N g β w + g * testAvg g β w (@pairs L N)) + 6*n^2*volume L +
      d * sweep n (offer N g β w) + g / 2 * sweep n (moment N g β w) + 2*g*n^3*N := by
  have he (x y : Site L) :
      oneCost N g β w x y ≤
      edgeValue (offered N g β w) x y + d * offer N g β w x y +
      g * ((contactMean N g β w x + moment N g β w x y) / 2 +
      2 * (sameSite y x * occupationMean N g β w x)) := by
    rw [← mul_assoc 2 (sameSite _ _)]
    cases N with
    | zero => omega
    | succ N => exact oneCost_bound N hg hb w hw x y
  have hh := sum_le_sum (s := cube L n) fun x _ => sum_le_sum (s := cube L n) fun y _ =>
    sum_le_sum (s := univ) fun a _ => he (x+a) (y+a)
  have hp := sweep_plain hl (contactMean N g β w)
  have hm := sweep_same hl (occupationMean N g β w)
  rw [contactMean_sum] at hp
  rw [occupationMean_sum] at hm
  simp only [sum_add_distrib,← mul_sum,← sum_div] at hh
  unfold sweep at hp hm
  rw [hp,hm] at hh
  have hu := sweep_kinetic N g β w hn hl
  unfold sweep at hu ⊢
  linarith only [hu,hh]

end BH

end
