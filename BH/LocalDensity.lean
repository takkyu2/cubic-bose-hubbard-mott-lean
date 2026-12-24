module

public import BH.Sectors

/-!
# Canonical density tests and the cost of shortages
-/

@[expose] public section
noncomputable section

/-!
## Canonical free energy increments from a translated creation operator
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def insertCube (N n : ℕ) (a : Site L) : Matrix (Fock L (N+1)) (Fock L N) ℝ :=
  ∑ x ∈ cube L n, (ann N (x+a))ᵀ

theorem insert_forward (N n : ℕ) (g β : ℝ) (w : Landscape L) :
    (∑ a : Site L, meanOp N g β w ((insertCube N n a)ᵀ * insertCube N n a)) =
    sweep n (offer N g β w) := by
  rw [sweep_translate]
  simp only [insertCube,transpose_sum,transpose_transpose,Matrix.mul_sum,Matrix.sum_mul,
    map_sum,offer_eq]

theorem insert_reverse (N n : ℕ) (g β : ℝ) (w : Landscape L) :
    (∑ a : Site L, meanOp (N+1) g β w (insertCube N n a * (insertCube N n a)ᵀ)) =
    sweep n (oneBody (N+1) g β w) := by
  rw [sweep_translate]
  simp only [insertCube,transpose_sum,transpose_transpose,Matrix.mul_sum,Matrix.sum_mul,
    map_sum,cre_ann,oneBody]
  exact sum_congr rfl fun _ _ => sum_comm

theorem insert_cost (N n : ℕ) (g β : ℝ) (w : Landscape L) :
    (∑ a : Site L, meanOp N g β w ((insertCube N n a)ᵀ *
      (extH (N+1) g w * insertCube N n a - insertCube N n a * extH N g w))) =
    sweep n (oneCost N g β w) := by
  rw [sweep_translate]
  have he (a : Site L) : extH (N+1) g w * insertCube N n a - insertCube N n a * extH N g w =
      ∑ x ∈ cube L n, (changeOne N g w (x+a))ᵀ := by
    rw [insertCube,Matrix.mul_sum,Matrix.sum_mul,← sum_sub_distrib]
    simp only [change_transpose]
  simp_rw [he]
  simp only [insertCube,transpose_sum,transpose_transpose,Matrix.mul_sum,Matrix.sum_mul,map_sum,
    oneCost]

def increment (N : ℕ) (g β : ℝ) (w : Landscape L) :=
  pot (extH (N+1) g w) β - pot (extH N g w) β

theorem insertion (N n : ℕ) (g : ℝ) {β : ℝ} (hb : 0 < β) (w : Landscape L) :
    (1 + β * increment N g β w) * sweep n (offer N g β w) ≤
    β * sweep n (oneCost N g β w) + sweep n (oneBody (N+1) g β w) := by
  rw [← insert_forward, ← insert_cost, ← insert_reverse, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have hi := Gibbs_change (ext_symm N g w) (ext_symm (N+1) g w) (insertCube N n a) hb
    (increment N g β w)
  rw [show increment N g β w + pot (extH N g w) β - pot (extH (N+1) g w) β = 0 by
    rw [increment,sub_add_cancel,sub_self],mul_zero,Real.exp_zero,one_mul] at hi
  exact hi

theorem count_lower (N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (w : Landscape L) {v : Landscape L} {a : ℝ} (hv : ∀ x, a ≤ v x) :
    a*N ≤ testAvg (N := N) g β w (countW v) := by
  have hh (m : Fock L N) : a*N ≤ countW v m := by
    apply le_trans _ (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hv x)
      (Nat.cast_nonneg (occ m x)))
    rw [← mul_sum,← Nat.cast_sum,occupation_sum]
  rw [testAvg_diag]
  apply le_trans _ (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hh m) (Gibbs_pos_diag g hβ w m))
  rw [← sum_mul]
  change _ ≤ (Gibbs (extH N g w) β).trace * _
  rw [Gibbs_trace (ext_symm _ _ _),one_mul]

variable {g h β : ℝ}

theorem Scale.weak_field (s : Scale L N g h) (hβ : h^2 ≤ β)
    (w : Landscape L) (hw : ∀ x, |w x| ≤ g * rho L N / 50000) :
    meanK N g β w ≤ 321/1000000 * (g * rho L N * N) ∧
    7/8 * meanK N g β w + g * testAvg g β w (@pairs L N) ≤
      500041/1000000 * (g * rho L N * N) := by
  have hp := (pow_pos s.pos 2).trans_le hβ
  have hu := s.ext_upper hβ w
  have ht := ext_trial N g hp w
  have hf : rho L N * ∑ x, w x ≤ g * rho L N * N / 50000 := by
    apply (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => (abs_le.mp (hw x)).2) s.ρ.le).trans
    rw [sum_const, card_univ, nsmul_eq_mul]
    change rho L N * (volume L * _) ≤ _
    rw [← mul_assoc, rho_volume]
    exact le_of_eq (by ring)
  have hk := s.ext_lower β w
  have ht0 := count_lower N g hp.le w fun x => (abs_le.mp (hw x)).1
  have he : errorScale L N g ≤ (g * rho L N * N) / 2^26 := by
    unfold errorScale
    linarith only [mul_le_mul_of_nonneg_right s.small
      (mul_nonneg (mul_pos s.coupling s.ρ).le (Nat.cast_nonneg (α := ℝ) N))]
  have ha : 0 ≤ g * rho L N * N := mul_nonneg (mul_pos s.coupling s.ρ).le (Nat.cast_nonneg N)
  have hm : trial L N g ≤ g * rho L N * N / 2 := by
    rw [trial_rho]
    exact sub_le_self _ (div_nonneg (mul_nonneg s.coupling.le (Nat.cast_nonneg _))
      (mul_pos (by norm_num) (volume_pos _)).le)
  constructor <;> linarith only [hu,ht,hf,hk,ht0,he,ha,hm]

theorem Scale.dyadic (s : Scale L N g h) (hl : h ≤ L+3) :
    ∃ k : ℕ, 2^k ≤ L+3 ∧ h ≤ 4*((2^k:ℕ):ℝ) ∧ ((2^k:ℕ):ℝ) ≤ h/2 := by
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (show (1:ℝ) ≤ h/2 by linarith [s.size])
    (show (1:ℝ) < 2 by norm_num)
  rw [pow_succ] at hk'
  refine ⟨k,?_,?_,?_⟩
  · exact_mod_cast (show (2:ℝ)^k ≤ L+3 by linarith [s.pos])
  · push_cast
    linarith
  · push_cast
    exact hk

variable {n : ℕ}

theorem Scale.face_loss (s : Scale L N g h) (ha : h ≤ 4*(n:ℝ)) :
    6*n^2*volume L ≤ (1/40000) * (n^6 * (g * rho L N * N)) := by
  have hh : h^4 ≤ (4*(n:ℝ))^4 := pow_le_pow_left₀ s.pos.le ha 4
  have he : h^2*(6*n^2*volume L) = 6*g*h^4*n^2*N := by rw [s.volume_eq]; ring
  apply le_of_mul_le_mul_left _ (pow_pos s.pos 2)
  rw [he,show h^2*(1/40000*(n^6*(g * rho L N * N))) =
    1/40000*(n^6*N) by linear_combination ((n:ℝ)^6*N/40000)*s.identity]
  have hg := s.coupling
  have hs := mul_le_mul hh s.small hg.le (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ n^2*N by positivity),
    show (0:ℝ) ≤ n^6*N by positivity]

theorem Scale.grain_loss (s : Scale L N g h) (ha : h ≤ 4*(n:ℝ)) :
    n^3 * g * N ≤ (1/10^9) * (n^6 * (g * rho L N * N)) := by
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.pos.le ha 3) s.ρ.le
  have hg := s.coupling
  linarith only [mul_le_mul_of_nonneg_right (s.bulk.trans hh)
    (show (0:ℝ) ≤ n^3*g*N by positivity), show (0:ℝ) ≤ n^3*g*N by positivity]

theorem Scale.offer_large (s : Scale L N g h) (hl : n ≤ L+3)
    (hn : (n:ℝ) ≤ h/2) (hb : h^2 ≤ β)
    (w : Landscape L) (hw : ∀ x, |w x| ≤ g * rho L N / 50000) :
    9995/10000 * (n^6*N) ≤ sweep n (offer N g β w) := by
  have hk := (s.weak_field hb w hw).1
  have hn' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2)
    (meanK_nonneg N g β w)
  have hh : n^2 * meanK N g β w ≤ (1/12000)*N := by
    linarith only [hn', mul_le_mul_of_nonneg_left hk (sq_nonneg h),
      congrArg (fun r : ℝ => r*N) s.identity, Nat.cast_nonneg (α := ℝ) N]
  apply le_trans _ (sweep_offer N g β w hl)
  have hv := volume_pos L
  linarith only [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ n^6 by positivity),
    show (0:ℝ) ≤ n^3 * volume L by positivity]

theorem Scale.cost_small (s : Scale L N g h) {k : ℕ} (hl : 2^k ≤ L+3)
    (ha : h ≤ 4 * ((2^k:ℕ):ℝ)) (hb : h^2 ≤ β)
    (w : Landscape L) (hw : ∀ x, |w x| ≤ g * rho L N / 50000) :
    sweep (2^k) (oneCost N g β w) ≤
      (10002/10000) * (((2^k:ℕ):ℝ)^6 * (g * rho L N * N)) +
      (g * rho L N / 50000) * sweep (2^k) (offer N g β w) := by
  let n := 2^k
  have hn : 0 < n := by unfold n; positivity
  have hp := ((pow_pos s.pos 2).trans_le hb).le
  have hc := sweep_cost s.number s.coupling.le hp w (fun x => (abs_le.mp (hw x)).2) hn hl
  have hm := sweep_moment_bound N s.coupling s.small hp w hl
  obtain ⟨hk,he⟩ := s.weak_field hb w hw
  have hs := s.grain_loss ha
  have hg := s.coupling
  have hρ := s.ρ
  have hd : 0 ≤ (n:ℝ)^6 * (g * rho L N * N) := by positivity
  have hu : g * sweep n (moment N g β w) ≤
      (100009/100000) * (n^6 * (g * rho L N * N)) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1 - 30*g by linarith only [s.small])
    change (1 - 30*g) * g * sweep n (moment N g β w) ≤
      n^6 * (2*g * testAvg g β w (@pairs L N) + 3/2 * meanK N g β w) +
      n^3 * g * N at hm
    change n^3 * g * N ≤ _ * (n^6 * (g * rho L N * N)) at hs
    linarith only [hm,hs,hd,mul_le_mul_of_nonneg_right s.small hd,
      mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ n^6 by positivity),
      mul_nonneg (show (0:ℝ) ≤ n^6 by positivity) (meanK_nonneg N g β w)]
  have hf := s.face_loss ha
  unfold n at *
  linarith only [hc,hu,hf,hs,hd,mul_le_mul_of_nonneg_left hk (show (0:ℝ) ≤ ((2^k:ℕ):ℝ)^6 by positivity),
    mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ ((2^k:ℕ):ℝ)^6 by positivity)]

theorem insert_arithmetic {μ β u A C M R : ℝ} (hA : 0 < A) (hu : 0 < u)
    (hb : 2^17 ≤ β*u)
    (hM : 9995/10000 * A ≤ M) (hC : C ≤ 10002/10000 * (A*u) + u/50000 * M)
    (hR : R ≤ 2*A) (h : (1+β*μ)*M ≤ β*C + R) :
    μ ≤ 1001/1000 * u := by
  have hp : 0 < β := pos_of_mul_pos_left (by linarith : 0 < β * u) hu.le
  have hm : 0 < M := by linarith
  apply le_of_mul_le_mul_left _ (mul_pos hp hm)
  linarith only [h,mul_le_mul_of_nonneg_left hC hp.le,hR,
    mul_le_mul_of_nonneg_left hM (mul_pos hp hu).le,mul_le_mul_of_nonneg_right hb hA.le, hm, hA]

theorem Scale.increment_le (s : Scale L N g h) (hl : h ≤ L+3)
    (hb : 2^17*h^2 ≤ β) (w : Landscape L) (hw : ∀ x, |w x| ≤ g * rho L N / 50000) :
    increment N g β w ≤ 1001/1000 * (g * rho L N) := by
  obtain ⟨k,hk,ha,hn⟩ := s.dyadic hl
  have hh : h^2 ≤ β := by linarith only [hb,sq_nonneg h]
  have hp := (pow_pos s.pos 2).trans_le hh
  have hn' : (0:ℝ) < N := by exact_mod_cast s.number
  refine insert_arithmetic (A := ((2^k:ℕ):ℝ)^6 * N) (by positivity) (mul_pos s.coupling s.ρ) ?_
    (s.offer_large hk hn hh w hw) ?_ ?_ (insertion N (2^k) g hp w)
  · linarith only [s.identity,mul_le_mul_of_nonneg_right hb (mul_pos s.coupling s.ρ).le]
  · convert s.cost_small hk ha hh w hw using 1
    ring
  apply (sweep_coh (N+1) g β w hk).2.trans
  rw [Nat.cast_add_one, mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [show (1:ℝ) ≤ N by exact_mod_cast s.number]) (by positivity)

end BH

end

/-!
## A local density equation with a heat-kernel remainder
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def spread (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :=
  occupationMean N g β w x + occupationMean N g β w y - 2 * oneBody N g β w x y

theorem spread_pos (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :
    0 ≤ spread N g β w x y := by
  obtain ⟨ι,inst,v,hv⟩ := oneBody_gram N g β w
  simp only [spread,occupationMean,hv,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_nonneg fun k _ => by nlinarith only [sq_nonneg (v x k - v y k)]

theorem oneBody_le {g β M : ℝ} {w : Landscape L}
    (h : ∀ x, occupationMean N g β w x ≤ M) (x y : Site L) :
    oneBody N g β w x y ≤ M := by
  have hp := spread_pos N g β w x y
  unfold spread at hp
  linarith only [hp,h x,h y]

theorem diffuse_offer {g β r M : ℝ} {w : Landscape L}
    (h : ∀ x, occupationMean N g β w x ≤ M) (hr : 0 ≤ r) (x : Site L) :
    (∑ y, walk L r x y * offer N g β w x y) ≤ walk L r x x + M := by
  have hh := sum_le_sum (s := univ) fun y _ =>
    mul_le_mul_of_nonneg_left (oneBody_le h x y) (walk_nonneg hr x y)
  rw [← sum_mul,walk_row,one_mul] at hh
  simp only [offer,mul_add,sum_add_distrib,sameSite,mul_ite,mul_one,mul_zero,sum_ite_eq',
    mem_univ,ite_true]
  linarith only [hh]

theorem offer_trace (N : ℕ) (g β r : ℝ) (w : Landscape L) (x y : Site L) :
    (total (extH N g w) β)⁻¹ *
      (thermal (extH N g w) (β-r) * (thermal (extH N g w) r * ann N y * (ann N x)ᵀ)).trace =
      offer N g β w x y := by
  rw [Matrix.mul_assoc (thermal _ r),← Matrix.mul_assoc, ← thermal_add (ext_symm _ _ _),
    sub_add_cancel,← offer_eq]
  change _ = (Gibbs (extH N g w) β * (ann N y * (ann N x)ᵀ)).trace
  rw [Gibbs,Matrix.smul_mul,trace_smul,smul_eq_mul]

theorem reverse_bound {g ω r β M : ℝ} (hg : 0 ≤ g) (w : Landscape L) (hw : ∀ x, -ω ≤ w x)
    (hr : 0 ≤ r) (hβ : r ≤ β) (h : ∀ y, occupationMean N g β w y ≤ M) (x : Site L) :
    reverseMass (extH (N+1) g w) (extH N g w) (ann N x) β r ≤
      Real.exp (ω*r) * (walk L r x x + M) := by
  let V := Real.exp (ω*r) • (∑ y, walk L r x y • (thermal (extH N g w) r * ann N y))
  have hv (i j) : (ann N x * thermal (extH (N+1) g w) r) i j ≤ V i j := by
    simp only [V,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact ann_walk hg w hw hr x i j
  have hh := plus_trace_mono _ (ann N x)ᵀ (thermal_ext_nonneg g w (sub_nonneg.mpr hβ))
    (fun i j => ann_nonneg x j i) hv
  rw [reverseMass]
  refine (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (total_pos (ext_symm _ _ _) β).le)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (diffuse_offer h hr x) (Real.exp_pos _).le)
  simp only [V, Matrix.smul_mul,Matrix.sum_mul,Matrix.mul_smul,trace_smul,
    trace_sum,smul_eq_mul,mul_sum]
  exact le_of_eq (sum_congr rfl fun y _ => by rw [← offer_trace N g β r w x y]; ring)

def siteCost (N : ℕ) (g β : ℝ) (w : Landscape L) (x : Site L) :=
  (∑ j, (spread N g β w x (x+step L j) + spread N g β w x (x-step L j))) / 2 +
    g * contactMean N g β w x

theorem contactMean_nonneg (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 ≤ β) (w : Landscape L) (x : Site L) :
    0 ≤ contactMean N g β w x := by
  apply testAvg_nonneg _ _ hb
  intro m
  rcases Nat.eq_zero_or_pos (occ m x) with h|h
  · simp [h]
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast h))

theorem siteCost_pos (N : ℕ) {g β : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ β)
    (w : Landscape L) (x : Site L) : 0 ≤ siteCost N g β w x :=
  add_nonneg (div_nonneg (sum_nonneg fun _ _ =>
    add_nonneg (spread_pos _ _ _ _ _ _) (spread_pos _ _ _ _ _ _)) (by norm_num))
    (mul_nonneg hg (contactMean_nonneg _ _ hb _ _))

theorem siteCost_eq (N : ℕ) (g β : ℝ) (w : Landscape L) (x : Site L) :
    meanOp (N+1) g β w ((ann N x)ᵀ * changeOne N g w x) =
    (lap L *ᵥ occupationMean (N+1) g β w) x / 2 +
    siteCost (N+1) g β w x + w x * occupationMean (N+1) g β w x := by
  rw [change_eq,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,ann_contact]
  simp only [Matrix.mul_sum,Matrix.mul_add,cre_ann,map_sub,map_add,map_smul,smul_eq_mul,
    map_sum,meanOp_diag,lap_vec,siteCost,spread,oneBody,contactMean,occupationMean,sum_add_distrib,
    sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Axis,Fintype.card_fin,Nat.cast_ofNat,← mul_sum]
  ring

theorem removal {g ω r β M : ℝ} (hg : 0 ≤ g) (w : Landscape L) (hw : ∀ x, -ω ≤ w x)
    (hr : 0 ≤ r) (hβ : r < β) (h : ∀ y, occupationMean N g β w y ≤ M)
    (x : Site L) (μ : ℝ) :
    (β-r) * ((lap L *ᵥ occupationMean (N+1) g β w) x / 2 + siteCost (N+1) g β w x -
      (μ+ω)*occupationMean (N+1) g β w x) ≤
      Real.exp (β*increment N g β w - (β-r)*μ + ω*r) * (walk L r x x + M) := by
  have hp := hr.trans_lt hβ
  have hh := Gibbs_remove (ext_symm (N+1) g w) (ext_symm N g w) (ann N x) hp r μ
  change (1 - (β-r)*μ) * meanOp (N+1) g β w ((ann N x)ᵀ * ann N x) +
    (β-r)*meanOp (N+1) g β w ((ann N x)ᵀ * changeOne N g w x) ≤
    Real.exp (β*increment N g β w - (β-r)*μ) * _ at hh
  rw [cre_ann,show meanOp (N+1) g β w (hop (N+1) x x) = occupationMean (N+1) g β w x from rfl,
    siteCost_eq] at hh
  rw [Real.exp_add,mul_assoc]
  apply le_trans _ (hh.trans (mul_le_mul_of_nonneg_left
    (reverse_bound hg w hw hr hβ.le h x) (Real.exp_pos _).le))
  have hs := occupationMean_pos (N+1) g hp.le w x
  linarith only [hs,mul_le_mul_of_nonneg_right (hw x)
    (mul_nonneg (sub_nonneg.mpr hβ.le) hs)]

theorem removal_bound {g u β r M : ℝ} (hg : 0 ≤ g) (hu : 0 < u)
    (w : Landscape L) (hw : ∀ x, -(u/10000) ≤ w x)
    (hr : 0 ≤ r) (hr' : u*r ≤ 1) (hb : 2^17 ≤ β*u)
    (h : ∀ y, occupationMean N g β w y ≤ M)
    (hi : increment N g β w ≤ 1001/1000 * u) (x : Site L) :
    (lap L *ᵥ occupationMean (N+1) g β w) x / 2 + siteCost (N+1) g β w x ≤
    1003/1000 * u * occupationMean (N+1) g β w x +
      u/10^7 * (walk L r x x + M) := by
  have hβ : 0 < β := pos_of_mul_pos_left (by linarith : 0 < β*u) hu.le
  have hs : r < β := lt_of_mul_lt_mul_right (by linarith : r*u < β*u) hu.le
  have hm := removal hg w hw hr hs h x (1002/1000 * u)
  let e := β*increment N g β w - (β-r)*(1002/1000*u) + u/10000*r
  have he : e ≤ -100 := by
    unfold e
    linarith only [hb,hr',mul_le_mul_of_nonneg_left hi hβ.le]
  have he' : Real.exp e ≤ (β-r) * (u/10^7) := by
    rw [← neg_neg e,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have hd : (1:ℝ)/100 ≤ (β-r)*(u/10^7) := by linarith only [hb,hr']
    linarith only [he,mul_le_mul_of_nonneg_left hd (Real.exp_pos (-e)).le,Real.add_one_le_exp (-e)]
  have hn := occupationMean_pos (N+1) g hβ.le w x
  have hd := add_nonneg (walk_nonneg hr x x) ((occupationMean_pos _ _ hβ.le _ _).trans (h x))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hs)
  unfold e at he'
  linarith only [hm,mul_le_mul_of_nonneg_right he' hd,
    mul_nonneg (sub_nonneg.mpr hs.le) (mul_nonneg hu.le hn)]

end BH

end

/-!
## A number-preserving double commutator for a smoothed donor
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

abbrev Lowering (L N : ℕ) := Matrix (Fock L N) (Fock L (N+1)) ℝ

def bracket (x y : Site L) : Lowering L N →ₗ[ℝ] Lowering L N where
  toFun C := C * hop (N+1) x y - hop N x y * C
  map_add' A D := by simp only [Matrix.add_mul,Matrix.mul_add]; abel
  map_smul' r A := by simp only [Matrix.smul_mul,Matrix.mul_smul,smul_sub,RingHom.id_apply]

theorem bracket_ann (N : ℕ) (x y i : Site L) :
    bracket x y (ann N i) = sameSite i x • ann N y := by
  change ann N i * hop (N+1) x y - hop N x y * ann N i = _
  rw [ann_hop,add_sub_cancel_left]

theorem ad_hop (N : ℕ) (x y i j : Site L) :
    ad (hop N i j) (hop N x y) =
      sameSite j x • hop N i y - sameSite i y • hop N x j := by
  cases N with
  | zero => simp [hop_zero,ad]
  | succ N =>
    have h := congrArg Matrix.transpose (ann_hop N y x i)
    rw [transpose_mul,transpose_add,transpose_mul,transpose_smul,hop_transpose,hop_transpose] at h
    rw [ad,← cre_ann N i j,Matrix.mul_assoc,ann_hop,Matrix.mul_add,
      ← Matrix.mul_assoc (hop _ x y),h,Matrix.add_mul,Matrix.mul_assoc,
      Matrix.mul_smul,Matrix.smul_mul,cre_ann,cre_ann]
    abel

theorem hop_ann_right (N : ℕ) (x y z : Site L) :
    hop N x y * ann N z = hop N x z * ann N y := by
  cases N with
  | zero => simp [hop_zero]
  | succ N => rw [← cre_ann,← cre_ann,Matrix.mul_assoc,Matrix.mul_assoc,ann_ann N y z]

theorem bracket_contact (N : ℕ) (x y i : Site L) :
    bracket x y (hop N i i * ann N i) =
      (2 * sameSite i x) • (hop N i i * ann N y) -
       sameSite i y • (hop N x i * ann N i) := by
  have he := ad_hop N x y i i
  rw [ad] at he
  have hs := eq_add_of_sub_eq he
  change (hop N i i * ann N i) * hop (N+1) x y - hop N x y * (hop N i i * ann N i) = _
  rw [Matrix.mul_assoc,ann_hop,Matrix.mul_add,← Matrix.mul_assoc,hs,Matrix.add_mul,
    Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,hop_ann_right N i y,
    Matrix.mul_assoc,two_mul,add_smul]
  abel

def oneSite (w : Landscape L) := lap L + diagonal w

theorem oneSite_vec (w f : Landscape L) (x : Site L) :
    (oneSite w *ᵥ f) x = (lap L *ᵥ f) x + w x * f x := by
  rw [oneSite,add_mulVec,Pi.add_apply,mulVec_diagonal]

theorem oneSite_entry (w : Landscape L) (i x : Site L) :
    oneSite w i x = (6+w i)*sameSite i x -
      ∑ j, (sameSite (i+step L j) x + sameSite (i-step L j) x) := by
  have hs := oneSite_vec w (fun z => sameSite z x) i
  rw [lap_vec] at hs
  have he : (oneSite w *ᵥ (fun z => sameSite z x)) i = oneSite w i x := by
    simp [mulVec,dotProduct,sameSite]
  rw [he] at hs
  linarith only [hs]

theorem bracket_change (N : ℕ) (g : ℝ) (w : Landscape L) (x y i : Site L) :
    bracket x y (changeOne N g w i) =
      oneSite w i x • ann N y +
        (2*g*sameSite i x) • (hop N i i * ann N y) -
        (g * sameSite i y) • (hop N x i * ann N i) := by
  rw [change_eq,map_sub,map_add,map_smul,map_smul,bracket_ann,bracket_contact,
    map_sum,oneSite_entry,sub_smul,sum_smul]
  simp only [map_add,bracket_ann,add_smul,smul_sub,smul_smul]
  rw [show g * (2*sameSite i x) = 2*g*sameSite i x by ring]
  abel

theorem ad_change (N : ℕ) (g : ℝ) (w : Landscape L) (x i : Site L) :
    ad (extH (N+1) g w) (hop (N+1) x i) =
      (changeOne N g w x)ᵀ * ann N i - (ann N x)ᵀ * changeOne N g w i := by
  rw [ad,← cre_ann,← change_transpose,changeOne,Matrix.sub_mul,Matrix.mul_sub]
  simp only [Matrix.mul_assoc]
  abel

theorem ad_product (x y : Site L) (A C : Lowering L N) :
    ad (hop (N+1) x y) (Aᵀ * C) =
      (bracket y x A)ᵀ * C - Aᵀ * bracket x y C := by
  simp only [bracket,LinearMap.coe_mk,AddHom.coe_mk,transpose_sub,transpose_mul,
    hop_transpose,Matrix.sub_mul,Matrix.mul_sub,ad,Matrix.mul_assoc]
  abel

def bodyRate (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :=
  meanOp (N+1) g β w ((ann N x)ᵀ * changeOne N g w y)

def triple (N : ℕ) (g β : ℝ) (w : Landscape L) (x i j y : Site L) :=
  meanOp (N+1) g β w ((ann N x)ᵀ * (hop N i j * ann N y))

theorem triple_nn (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 ≤ β) (w : Landscape L)
    (x i j y : Site L) : 0 ≤ triple N g β w x i j y := by
  apply meanOp_nonneg g hb
  intro m n
  rw [Matrix.mul_apply]
  refine sum_nonneg fun k _ => mul_nonneg (ann_nonneg x k m) ?_
  rw [Matrix.mul_apply]
  exact sum_nonneg fun a _ => mul_nonneg (hop_nonneg _ _ _ _) (ann_nonneg _ _ _)

theorem rate_flip (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :
    meanOp (N+1) g β w ((changeOne N g w x)ᵀ * ann N y) = bodyRate N g β w y x := by
  rw [← meanOp_T,transpose_mul,transpose_transpose]
  rfl

theorem exchange_trial (N : ℕ) {g β : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ β)
    (w : Landscape L) (x y i j : Site L) :
    meanOp (N+1) g β w
      (ad (hop (N+1) j y) (ad (extH (N+1) g w) (hop (N+1) x i))) ≤
      (oneSite w x y * oneBody (N+1) g β w j i +
        2*g*sameSite x y * triple N g β w j x x i -
        sameSite x y * bodyRate N g β w j i) +
      (oneSite w i j * oneBody (N+1) g β w x y +
        2*g*sameSite i j * triple N g β w x i i y -
        sameSite i j * bodyRate N g β w y x) := by
  rw [ad_change,show ad (hop (N+1) j y) (_ - _) =
      ad (hop (N+1) j y) ((changeOne N g w x)ᵀ * ann N i) -
      ad (hop (N+1) j y) ((ann N x)ᵀ * changeOne N g w i) by
        rw [ad,ad,ad,Matrix.mul_sub,Matrix.sub_mul]; abel,
    ad_product,ad_product]
  simp only [bracket_ann,bracket_change,transpose_smul,transpose_add,transpose_sub,
    transpose_mul,hop_transpose,Matrix.sub_mul,Matrix.add_mul,
    Matrix.mul_sub,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_assoc,cre_ann,map_add,map_sub,map_smul,smul_eq_mul,rate_flip]
  have hh := mul_nonneg (mul_nonneg hg (same_nonneg x j)) (triple_nn N g hb w x x y i)
  have hh' := mul_nonneg (mul_nonneg hg (same_nonneg i y)) (triple_nn N g hb w x j i i)
  unfold oneBody bodyRate triple at *
  linarith only [hh,hh']

end BH

end

/-!
## Averaging exchange trials against heat kernels
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def blockSum (P : Orb L) : (Site L → Site L → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ x, ∑ y, P x y * f x y
  map_add' f g := by simp [mul_add,sum_add_distrib]
  map_smul' c f := by simp [mul_sum,mul_left_comm c]

theorem blockSum_eq (P : Orb L) (f : Site L → Site L → ℝ) :
    blockSum P f = ∑ x, ∑ y, P x y * f x y := rfl

theorem blockSum_rev {P : Orb L} (hp : Pᵀ = P) (f : Site L → Site L → ℝ) :
    blockSum P (fun x y => f y x) = blockSum P f := by
  rw [blockSum_eq,blockSum_eq,sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    congrArg (· * f x y) (congrArg (fun M : Orb L => M x y) hp)

theorem blockSum_add (P : Orb L) (f g : Site L → Site L → ℝ) :
    blockSum P (fun x y => f x y + g x y) = blockSum P f + blockSum P g := map_add _ _ _

theorem blockSum_factor (P : Orb L) (f g : Site L → Site L → ℝ) (a b : ℝ) :
    blockSum P (fun x y => a*f x y + b*g x y) = a*blockSum P f + b*blockSum P g := by
  simp only [blockSum_eq,mul_add,sum_add_distrib,mul_sum]
  simp only [mul_left_comm a,mul_left_comm b]

theorem blockSum_comm (A D : Orb L) (f : Site L → Site L → Site L → Site L → ℝ) :
    blockSum A (fun x y => blockSum D (f x y)) =
      blockSum D (fun i j => blockSum A (fun x y => f x y i j)) := by
  simp only [blockSum_eq,mul_sum]
  conv_lhs =>
    arg 2; ext x; rw [sum_comm]
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem blockSum_mono {P : Orb L} (hp : ∀ x y, 0 ≤ P x y) {f g : Site L → Site L → ℝ}
    (h : ∀ x y, f x y ≤ g x y) : blockSum P f ≤ blockSum P g :=
  sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h x y) (hp x y)

def packet (p : Landscape L) : Orb L := Matrix.of fun x y => p x * p y

theorem packet_symm (p : Landscape L) : (packet p)ᵀ = packet p := by
  ext
  exact mul_comm _ _

def transferOp (N : ℕ) (p f : Landscape L) :=
  ∑ x, ∑ i, (p x*f i) • hop N x i

def components (N : ℕ) (g β : ℝ) (w : Landscape L) (x y i j : Site L) :=
  meanOp N g β w (ad (hop N j y) (ad (extH N g w) (hop N x i)))

theorem ad_sum {ι κ : Type} [Fintype ι] [Fintype κ] (A : SqR ι) (u : κ → SqR ι) :
    ad A (∑ i, u i) = ∑ i, ad A (u i) := by simp only [ad,Matrix.mul_sum,Matrix.sum_mul,sum_sub_distrib]

theorem sum_ad {ι κ : Type} [Fintype ι] [Fintype κ] (A : SqR ι) (u : κ → SqR ι) :
    ad (∑ i, u i) A = ∑ i, ad (u i) A := by simp only [ad,Matrix.mul_sum,Matrix.sum_mul,sum_sub_distrib]

theorem ad_scale {ι : Type} [Fintype ι] (A D : SqR ι) (b : ℝ) :
    ad A (b • D) = b • ad A D ∧ ad (b • A) D = b • ad A D := by
  simp only [ad,Matrix.mul_smul,Matrix.smul_mul,smul_sub,and_self]

theorem transfer_sum (N : ℕ) (g β : ℝ) (w p f : Landscape L) :
    meanOp N g β w (ad (transferOp N p f)ᵀ (ad (extH N g w) (transferOp N p f))) =
      blockSum (packet p) (fun x y => blockSum (packet f) (components N g β w x y)) := by
  simp only [transferOp,transpose_sum,transpose_smul,hop_transpose,ad_sum,
    (ad_scale _ _ _).1,sum_ad,(ad_scale _ _ _).2,map_sum,map_smul,smul_eq_mul,
    blockSum_eq,mul_sum,packet,of_apply,components]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem smooth_sign (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 < β) (w p : Landscape L)
    {t : ℝ} (_ht : 0 ≤ t) :
    0 ≤ blockSum (packet p) (fun x y =>
      blockSum (walk L t) (components N g β w x y)) := by
  let f := fun z i => walk L (t/2) z i
  have hm (C : Site L → Site L → ℝ) :
      blockSum (walk L t) C = ∑ z, blockSum (packet (f z)) C := by
    have he (i j) : walk L t i j = ∑ z, f z i * f z j := by
      unfold f
      simp_rw [fun z => walk_symm (t/2) z i]
      rw [← Matrix.mul_apply,← walk_add,add_halves]
    simp only [blockSum_eq,he,sum_mul,packet,of_apply]
    conv_lhs =>
      arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
  simp_rw [hm]
  rw [show (fun x y => ∑ z, blockSum (packet (f z)) (components N g β w x y)) =
    ∑ z, (fun x y => blockSum (packet (f z)) (components N g β w x y)) by
      ext x y; simp, map_sum]
  refine sum_nonneg fun z _ => ?_
  rw [← transfer_sum]
  exact double_ad (ext_symm _ _ _) _ hb

def localMix (N : ℕ) (g β : ℝ) (w : Landscape L) (x y i j : Site L) :=
  oneSite w x y * oneBody (N+1) g β w i j +
  2*g*sameSite x y * triple N g β w i x x j -
  sameSite x y * bodyRate N g β w i j

def mixing (N : ℕ) (g β : ℝ) (w : Landscape L) (P Q : Orb L) :=
  blockSum P (fun x y => blockSum Q (localMix N g β w x y))

theorem localMix_symm (N : ℕ) (g β : ℝ) (w : Landscape L) (x y i j : Site L) :
    localMix N g β w x y j i =
      oneSite w x y * oneBody (N+1) g β w i j +
      2*g*sameSite x y * triple N g β w i x x j -
      sameSite x y * bodyRate N g β w j i := by
  rw [localMix,oneBody_symm (N+1) _ _ _ j i]
  have he : triple N g β w j x x i = triple N g β w i x x j := by
    rw [triple,← meanOp_T,transpose_mul,transpose_mul,transpose_transpose,
      hop_transpose,Matrix.mul_assoc]
    rfl
  rw [he]

theorem walk_T (L : ℕ) (t : ℝ) : (walk L t)ᵀ = walk L t := by
  ext x y
  exact walk_symm t _ _

theorem smooth_exchange (N : ℕ) {g β : ℝ} (hg : 0 ≤ g) (hb : 0 < β)
    (w p : Landscape L) (hp : ∀ x, 0 ≤ p x) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ mixing N g β w (packet p) (walk L t) + mixing N g β w (walk L t) (packet p) := by
  let f := localMix N g β w
  have he (x y i j : Site L) :
      components (N+1) g β w x y i j ≤ f x y j i + f i j y x := by
    unfold f
    rw [localMix_symm N _ _ _ i j x y]
    exact exchange_trial N hg hb.le w x y i j
  apply (smooth_sign (N+1) g hb w p ht).trans
  have hm (x y : Site L) : blockSum (walk L t) (components (N+1) g β w x y) ≤
       blockSum (walk L t) (f x y) + blockSum (walk L t) (fun i j => f i j y x) := by
    have hh := blockSum_mono (walk_nonneg ht) (he x y)
    rwa [blockSum_add,blockSum_rev (walk_T _ _) (f x y)] at hh
  have hk := blockSum_mono (P := packet p) (fun x y => mul_nonneg (hp x) (hp y)) hm
  rw [blockSum_add,blockSum_comm (packet p) (walk L t) (fun x y i j => f i j y x)] at hk
  simp_rw [fun i j => blockSum_rev (packet_symm p) (f i j)] at hk
  exact hk

def localPair (N : ℕ) (g β : ℝ) (w : Landscape L) (Q : Orb L) (x : Site L) :=
  blockSum Q (fun i j => triple N g β w i x x j)

theorem mixing_eq (N : ℕ) (g β : ℝ) (w : Landscape L) (P Q : Orb L) :
    mixing N g β w P Q =
      blockSum P (fun x y => oneSite w x y) * blockSum Q (oneBody (N+1) g β w) +
      2*g*(∑ x, P x x * localPair N g β w Q x) -
      P.trace * blockSum Q (bodyRate N g β w) := by
  have he (x y : Site L) : blockSum Q (localMix N g β w x y) =
      oneSite w x y * blockSum Q (oneBody (N+1) g β w) +
        (2*g*sameSite x y) * localPair N g β w Q x -
        sameSite x y * blockSum Q (bodyRate N g β w) := by
    simp only [localMix,localPair,blockSum_eq,mul_add,mul_sub,sum_add_distrib,
      sum_sub_distrib,mul_sum]
    congr 1
    · congr 1 <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [mixing,he,blockSum_eq P,trace,diag_apply,mul_add,mul_sub,sum_add_distrib,
    sum_sub_distrib,sameSite,mul_ite,ite_mul,zero_mul,mul_zero,mul_one,one_mul,
    sum_ite_eq,mem_univ,ite_true,sum_mul,mul_sum]
  simp only [mul_assoc]
  exact congrArg (fun z => _ + z - _) (sum_congr rfl fun x _ => by ring)

end BH

end

/-!
## On-diagonal heat-kernel estimate via Neumann comparison and the occupation sum
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem lap_form (v : Landscape L) :
    v ⬝ᵥ lap L *ᵥ v = ∑ j, ∑ x, (v (x+step L j) - v x)^2 := by
  have he (a : Site L) :
      (∑ x, (v (x+a)-v x)^2) = ∑ x, v x * (2*v x - (v (x+a) + v (x-a))) := by
    have h₁ : ∑ x, v (x+a)^2 = ∑ x, v x^2 :=
      Equiv.sum_comp (Equiv.addRight a) (fun x => v x^2)
    have h₂ : (∑ x, v x * v (x-a)) = ∑ x, v (x+a)*v x := by
      rw [← Equiv.sum_comp (Equiv.addRight a)]
      simp only [Equiv.coe_addRight,add_sub_cancel_right]
    simp only [sub_sq,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← mul_sum,
      h₁,h₂,mul_left_comm (v _) 2,mul_comm (v _) (v (_+a)), ← sq, mul_assoc (2:ℝ)]
    ring
  simp_rw [he]
  rw [sum_comm]
  simp only [dotProduct,lap_vec,sum_sub_distrib,← mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem lap_neumann (n : ℕ) (v : Landscape L) :
    v ⬝ᵥ boxLap L n *ᵥ v ≤ v ⬝ᵥ lap L *ᵥ v := by
  rw [lap_form,boxLap,Matrix.sum_mulVec,dotProduct_sum]
  refine sum_le_sum fun j _ => ?_
  rw [axis_form]
  exact sum_le_sum fun _ _ => by split <;> first | exact sq_nonneg _ | rw [sq]

theorem total_mono {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A D : SqR ι} (hA : Aᵀ = A) (hD : Dᵀ = D) {t : ℝ} (ht : 0 < t)
    (h : ∀ v : ι → ℝ, v ⬝ᵥ D *ᵥ v ≤ v ⬝ᵥ A *ᵥ v) : total A t ≤ total D t := by
  have hp := pot_comparison hA hD ht
  have hn : (Gibbs A t * (D - A)).trace ≤ 0 := by
    obtain ⟨U,E,hu,ha⟩ := split_real hA
    rw [Gibbs,Matrix.smul_mul,trace_smul,smul_eq_mul,thermal_form hu ha, trace_spectral]
    apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (total_pos hA t).le)
    refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (weight_pos _ _).le ?_
    rw [sub_mulVec,dotProduct_sub]
    exact sub_nonpos.mpr (h _)
  have hl := sub_nonpos.mp (hp.trans hn)
  rw [pot,pot,div_le_div_iff_of_pos_right ht,neg_le_neg_iff] at hl
  exact (Real.log_le_log_iff (total_pos hA t) (total_pos hD t)).mp hl

theorem box_spectral {n : ℕ} (b : BoxModes univ (boxLap L n)) :
    boxLap L n = b.R * diagonal b.e * b.Rᵀ := by
  rw [← b.spec,← Matrix.mul_assoc,← Matrix.mul_assoc,mul_eq_one_comm.mp b.ortho,one_mul,
    Matrix.mul_assoc,mul_eq_one_comm.mp b.ortho,mul_one]

theorem walk_total (L : ℕ) {a w : ℝ} (hw : 0 < w) (ha : w^2 ≤ a) :
    total (lap L) a ≤ 1 + 7/2 * volume L / w^3 := by
  let b := fullModes L
  have hp := (pow_pos hw 2).trans_le ha
  have hd : (boxLap L (L+3))ᵀ = boxLap L (L+3) := by
    rw [box_spectral b,transpose_mul,transpose_mul,transpose_transpose,diagonal_transpose,
      Matrix.mul_assoc]
  apply (total_mono (lap_symm L) hd hp (lap_neumann _)).trans
  rw [total_form b.ortho (box_spectral b)]
  apply le_trans _ (add_le_add le_rfl (bose_volume L hw ha))
  rw [← sum_erase_add _ _ (mem_univ b.z),b.constant,weight,mul_zero,Real.exp_zero,add_comm]
  refine add_le_add le_rfl ?_
  rw [← sum_erase_add _ _ (mem_univ b.z),show (fullModes L).e b.z = 0 from b.constant,
    mul_zero,bose_zero,add_zero]
  refine sum_le_sum fun i hi => ?_
  have ha' := mul_pos hp (b.positive _ hi)
  rw [weight,neg_mul,Real.exp_neg,← one_div,bose]
  exact one_div_le_one_div_of_le (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha'))
    (sub_le_self _ zero_le_one)

theorem walk_return (x : Site L) {a w : ℝ} (hw : 0 < w) (ha : w^2 ≤ a) :
    walk L a x x ≤ 1/volume L + 7/2 / w^3 := by
  have ht : total (lap L) a = volume L * walk L a x x := by
    unfold total
    change ∑ y, walk L a y y = _
    have hh (y : Site L) : walk L a y y = walk L a x x := by
      simpa only [add_sub_cancel] using walk_shift a x x (y-x)
    rw [sum_congr rfl (fun y _ => hh y), sum_const,nsmul_eq_mul,card_univ]
    rfl
  apply le_of_mul_le_mul_left _ (volume_pos L)
  rw [← ht,mul_add,mul_one_div_cancel (volume_pos L).ne']
  convert walk_total L hw ha using 1
  ring

theorem Scale.return_small {g h : ℝ} (s : Scale L N g h) (hl : h ≤ L+3) (x : Site L) :
    walk L (h^2) x x ≤ rho L N := by
  apply (walk_return x s.pos le_rfl).trans
  have he : h^3 ≤ volume L := by rw [BH.volume_eq]; exact pow_le_pow_left₀ s.pos.le hl 3
  have hh := pow_pos s.pos 3
  apply (add_le_add (one_div_le_one_div_of_le hh he) le_rfl).trans
  rw [← add_div,div_le_iff₀ hh]
  linarith only [s.bulk]

end BH

end

/-!
## The kinetic price and the retained population of a heat average
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem block_trace (P : Orb L) (f : Site L → Site L → ℝ) (hf : ∀ x y, f x y = f y x) :
    blockSum P f = (P * Matrix.of f).trace := by
  simp only [blockSum_eq,trace,diag_apply,Matrix.mul_apply,of_apply]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hf x y]

theorem lap_block (f : Site L → Site L → ℝ) :
    blockSum (lap L) f = ∑ x, (lap L *ᵥ f x) x := by
  rw [blockSum_eq]
  exact sum_congr rfl fun x _ => rfl

theorem block_kinetic (N : ℕ) (g β : ℝ) (w : Landscape L) :
    blockSum (lap L) (oneBody N g β w) = meanK N g β w := by
  have hh (v : Site L) :
      (∑ a, oneBody N g β w a (a-v)) = coh N g β w v := by
    have he := coh_pair N g β w v 0
    simpa only [coh,sub_eq_add_neg,add_zero,zero_add,neg_zero] using he
  rw [lap_block,coh_kinetic]
  simp only [lap_vec,sum_sub_distrib,← mul_sum,oneBody_trace]
  rw [sum_comm]
  simp only [sum_add_distrib,hh,incoh,sum_sub_distrib,sum_const,card_univ,Axis,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]
  unfold coh
  ring

theorem tangent_block {ι : Type} [Fintype ι] [DecidableEq ι] {A D : SqR ι}
    (ha : Aᵀ = A) (hd : ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ D *ᵥ v) (t : ℝ) :
    D.trace - t * (A * D).trace ≤ (thermal A t * D).trace := by
  obtain ⟨U,E,hu,he⟩ := split_real ha
  rw [thermal_form hu he]
  have hz : U * diagonal (fun i => weight (E i) 0) * Uᵀ = 1 := by
    rw [← thermal_form hu he, evolution_zero]
  have h0 : D.trace = ∑ i, weight (E i) 0 * U.col i ⬝ᵥ D *ᵥ U.col i := by
    rw [← trace_spectral,hz,one_mul]
  rw [h0,he,trace_spectral,trace_spectral,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc,← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (hd _)
  simp only [weight,zero_mul,neg_zero,Real.exp_zero,sub_eq_add_neg,neg_mul,add_comm]
  exact Real.add_one_le_exp _

theorem matrix_oneBody (N : ℕ) (g β : ℝ) (w : Landscape L) (v : Landscape L) :
    0 ≤ v ⬝ᵥ Matrix.of (oneBody N g β w) *ᵥ v := by
  obtain ⟨ι,inst,f,hf⟩ := oneBody_gram N g β w
  let C : Matrix (Site L) ι ℝ := Matrix.of f
  have he : Matrix.of (oneBody N g β w) = C*Cᵀ := by
    ext x y
    exact hf x y
  rw [he,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

theorem block_floor (N : ℕ) (g β : ℝ) (w : Landscape L) (t : ℝ) :
    N - t*meanK N g β w ≤ blockSum (walk L t) (oneBody N g β w) := by
  have hh := tangent_block (lap_symm L) (matrix_oneBody N g β w) t
  have he : (Matrix.of (oneBody N g β w)).trace = N := oneBody_trace _ _ _ _
  rw [he,← block_trace _ _ (oneBody_symm _ _ _ _),← block_trace _ _ (oneBody_symm _ _ _ _),
    block_kinetic] at hh
  exact hh

theorem block_ceiling (N : ℕ) (g β : ℝ) (w : Landscape L) {t : ℝ} (ht : 0 ≤ t) :
    blockSum (walk L t) (oneBody N g β w) ≤ N := by
  have he := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ =>
    mul_nonneg (walk_nonneg ht x y) (spread_pos N g β w x y)
  have hx : ∑ x, ∑ y, walk L t x y * occupationMean N g β w x = N := by
    simp only [← sum_mul,walk_row,one_mul,occupationMean_sum]
  have hy : ∑ x, ∑ y, walk L t x y * occupationMean N g β w y = N := by
    rw [sum_comm]
    simp only [← sum_mul,walk_col,one_mul,occupationMean_sum]
  simp only [spread,mul_sub,mul_add,sum_const_zero,sum_sub_distrib,sum_add_distrib,hx,hy,
    mul_left_comm (walk L t _ _) 2,← mul_sum] at he
  rw [blockSum_eq]
  linarith only [he]

theorem split_energy (u t : ℝ) :
    t*(weight u t*u) ≤ weight u (t/2) := by
  have he : t*u ≤ Real.exp (t*u/2) := by
    rcases le_total (t*u) 0 with h|h
    · exact h.trans (Real.exp_pos _).le
    rw [show t*u/2 = t*u/4 + t*u/4 by ring,Real.exp_add,← sq]
    have hp := pow_le_pow_left₀ (by linarith only [h]) (Real.add_one_le_exp (t*u/4)) 2
    linarith only [hp,sq_nonneg (t*u/4-1)]
  apply le_trans (le_of_eq (show t*(weight u t*u) = t*u*weight u t by ring))
  apply le_trans (mul_le_mul_of_nonneg_right he (weight_pos _ _).le)
  unfold weight
  rw [← Real.exp_add]
  exact le_of_eq (by congr 1;ring)

theorem thermal_half_trace {ι : Type} [Fintype ι] [DecidableEq ι] {A : SqR ι} (ha : Aᵀ = A)
    (t : ℝ) : t * (thermal A t * A).trace ≤ total A (t/2) := by
  obtain ⟨U,E,hu,he⟩ := split_real ha
  rw [thermal_form hu he,total_form hu he,he]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ U,hu,one_mul,← Matrix.mul_assoc (diagonal _),diagonal_mul_diagonal,
    trace_mul_comm,Matrix.mul_assoc,hu,mul_one]
  simp only [trace,diag_apply,diagonal_apply_eq,mul_sum]
  exact sum_le_sum fun _ _ => split_energy _ _

theorem walk_energy (w : Landscape L) {d : ℝ} (hw : ∀ x, w x ≤ d)
    {t : ℝ} (ht : 0 < t) :
    blockSum (walk L t) (fun x y => oneSite w x y) ≤
      total (lap L) (t/2) / t + d*(walk L t).trace := by
  have hh : blockSum (walk L t) (fun x y => lap L x y) ≤ total (lap L) (t/2)/t := by
    rw [block_trace _ (fun x y => lap L x y) (fun x y => congrArg (fun P : Orb L => P y x) (lap_symm L)),
      le_div_iff₀ ht,mul_comm]
    exact thermal_half_trace (lap_symm L) t
  apply le_trans _ (add_le_add_left hh _)
  simp only [oneSite,blockSum_eq,Matrix.add_apply,diagonal_apply,mul_ite,mul_zero,mul_add,
    sum_add_distrib,sum_ite_eq,mem_univ,ite_true,trace,diag_apply,mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun x _ => ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hw x) (walk_nonneg ht.le _ _)

end BH

end

/-!
## Reverse Poincaré inequality and second differences for the periodic lattice
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem rate_cap {r b : ℝ} (hr : 0 ≤ r) {f d : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (d t) t)
    (h : ∀ t ∈ Set.Icc 0 r, d t ≤ b) : f r ≤ f 0 + r*b := by
  have hh : AntitoneOn (fun t => f t - t*b) (Set.Icc 0 r) := by
    have he (t : ℝ) := (hd t).sub ((hasDerivAt_id' t).mul_const b)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t _ => (he t).continuousAt.continuousWithinAt)
      (fun t _ => (he t).hasDerivWithinAt) ?_
    intro t ht
    simpa only [one_mul,sub_nonpos] using h t (interior_subset ht)
  simpa only [zero_mul,sub_zero,sub_le_iff_le_add] using
    hh (Set.left_mem_Icc.mpr hr) (Set.right_mem_Icc.mpr hr) hr

theorem diffuse_low {r b : ℝ} (hr : 0 ≤ r) {f : Landscape L}
    (hf : ∀ x, (lap L *ᵥ f) x ≤ b) (x : Site L) : f x ≤ diffuse r f x + r*b := by
  have hh (t : ℝ) (ht : t ∈ Set.Icc 0 r) : - - diffuse t (lap L *ᵥ f) x ≤ b := by
    simpa only [neg_neg,diffuse_const] using diffuse_mono ht.1 (g := fun _ => b) hf x
  have hm := rate_cap hr (fun t => (diffuse_deriv t f x).neg) hh
  simp only [Pi.neg_apply,diffuse_zero] at hm
  linarith only [hm]

theorem diffuse_lap (t : ℝ) (f : Landscape L) :
    diffuse t (lap L *ᵥ f) = lap L *ᵥ diffuse t f := by
  rw [diffuse,diffuse,mulVec_mulVec,mulVec_mulVec,walk,thermal_comm (lap_symm _)]

theorem lap_square (f : Landscape L) (x : Site L) :
    (lap L *ᵥ (fun y => f y^2)) x - 2*f x*(lap L *ᵥ f) x = -fgrad f x := by
  rw [lap_vec,lap_vec,fgrad,neighbors_apply x (fun y => (f x - f y)^2)]
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Axis,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,← mul_sum]
  ring

theorem diffuse_square {r : ℝ} (hr : 0 ≤ r) (f : Landscape L) (x : Site L) :
    diffuse r f x ^ 2 ≤ diffuse r (fun y => f y^2) x := by
  have hh := sum_nonneg (s := univ) fun y _ => mul_nonneg (walk_nonneg hr x y)
    (sq_nonneg (f y - diffuse r f x))
  simp only [sub_sq, mul_add,mul_sub, sum_add_distrib,sum_sub_distrib, ← mul_assoc (walk _ _ _ _) _ (diffuse r f x),
    mul_left_comm (walk _ _ _ _) 2,
    ← mul_sum,← sum_mul,walk_row] at hh
  simp only [diffuse,mulVec,dotProduct] at *
  linarith only [hh]

theorem diff_step (t : ℝ) (f : Landscape L) (x a : Site L) :
    diffuse t (fun y => f (y+a) - f y) x = diffuse t f (x+a) - diffuse t f x := by
  rw [diffuse_shift]
  simp only [diffuse,mulVec,dotProduct,mul_sub,sum_sub_distrib]

theorem fgrad_step (f : Landscape L) (x : Site L) (j : Axis) :
    (f (x+step L j)-f x)^2 ≤ fgrad f x := by
  rw [fgrad,neighbors_apply x (fun y => (f x - f y)^2),sub_sq_comm]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans
    (single_le_sum (f := fun k => (f x-f (x+step L k))^2 + (f x-f (x-step L k))^2)
      (fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ j))

theorem diffuse_energy (r t : ℝ) (f : Landscape L) (x : Site L) :
    HasDerivAt (fun s => diffuse (r-s) (fun y => diffuse s f y^2) x)
      (-diffuse (r-t) (fgrad (diffuse t f)) x) t := by
  let p (s : ℝ) (y : Site L) := diffuse s f y^2
  let d (y : Site L) := 2 * diffuse t f y * (-(lap L *ᵥ diffuse t f) y)
  have hd (y : Site L) : HasDerivAt (fun s => p s y) (d y) t := by
    simpa only [Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,diffuse_lap,p,d] using
      (diffuse_deriv t f y).fun_pow 2
  have hh := diffuse_time r t hd x
  have he : lap L *ᵥ p t + d = -fgrad (diffuse t f) := by
    ext y
    rw [Pi.add_apply,Pi.neg_apply,← lap_square]
    simp only [d,p,mul_neg,sub_eq_add_neg]
  rw [he, diffuse,mulVec_neg,Pi.neg_apply] at hh
  exact hh

theorem reverse_poincare {r : ℝ} (hr : 0 ≤ r) (f : Landscape L) (x : Site L) (j : Axis) :
    r*(diffuse r f (x+step L j) - diffuse r f x)^2 ≤
      diffuse r (fun y => f y^2) x - diffuse r f x ^ 2 := by
  have hh (t : ℝ) (ht : t ∈ Set.Icc 0 r) :
      -diffuse (r-t) (fgrad (diffuse t f)) x ≤ -(diffuse r f (x+step L j) - diffuse r f x)^2 := by
    have ha := sub_nonneg.mpr ht.2
    have hm := (diffuse_square ha (fun y => diffuse t f (y+step L j)-diffuse t f y) x).trans
      (diffuse_mono ha (fun y => fgrad_step (diffuse t f) y j) x)
    rw [diff_step,← diffuse_add,sub_add_cancel] at hm
    exact neg_le_neg hm
  have he := rate_cap hr (fun t => diffuse_energy r t f x) hh
  rw [sub_self,sub_zero,diffuse_zero,diffuse_zero] at he
  linarith only [he]

theorem gradient_cap {r M : ℝ} (hr : 0 ≤ r) {f : Landscape L}
    (hl : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ M) (x : Site L) (j : Axis) :
    r*(diffuse r f (x+step L j) - diffuse r f x)^2 ≤ M^2/4 := by
  have hh := diffuse_mono hr (f := fun y => f y^2) (g := fun y => M*f y)
    (fun y => by rw [sq]; exact mul_le_mul_of_nonneg_right (hu y) (hl y)) x
  rw [diffuse_constant] at hh
  linarith only [hh,reverse_poincare hr f x j,sq_nonneg (diffuse r f x - M/2)]

theorem diffuse_curvature {r M : ℝ} (hr : 0 < r) {f : Landscape L}
    (hl : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ M) (x : Site L) (j : Axis) :
    2 * diffuse r f x - diffuse r f (x+step L j) - diffuse r f (x-step L j) ≤ M / r := by
  let t := r/2
  have ht : 0 < t := half_pos hr
  let p (y : Site L) := diffuse t f (y+step L j) - diffuse t f y
  have hh := reverse_poincare ht.le p (x-step L j) j
  rw [sub_add_cancel] at hh
  have hm : t * diffuse t (fun y => p y^2) (x-step L j) ≤ M^2/4 := by
    rw [← diffuse_constant]
    exact (diffuse_mono ht.le (g := fun _ => M^2/4)
      (fun y => gradient_cap ht.le hl hu y j) _).trans (diffuse_const t _ _).le
  have hd := mul_le_mul_of_nonneg_left hh ht.le
  have he (y : Site L) : diffuse t p y = diffuse r f (y+step L j) - diffuse r f y := by
    rw [show r = t+t by exact (add_halves _).symm,diffuse_add]
    exact diff_step t (diffuse t f) _ _
  have hs := mul_nonneg ht.le (sq_nonneg (diffuse t p (x-step L j)))
  rw [he,he,sub_add_cancel] at hd
  rw [he,sub_add_cancel] at hs
  unfold t at hd hs hm
  rw [le_div_iff₀ hr]
  apply le_of_sq_le_sq _ ((hl x).trans (hu x))
  linarith only [hd,hs,hm]

end BH

end

/-!
## Recover a pointwise bound from averages on a periodic cube
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem first_step_le {a : Site L} {b : ℝ} {f : Landscape L}
    (h : ∀ x, 2*f x - f (x+a) - f (x-a) ≤ b) (x : Site L) (k : ℕ) :
    f (x+k•a) - f (x+(k+1)•a) ≤ f x - f (x+a) + k*b := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc := h (x+(k+1)•a)
    rw [show x+(k+1)•a-a = x+k•a by rw [succ_nsmul,← add_assoc,add_sub_cancel_right],
      show x+(k+1)•a+a = x+(k+2)•a by rw [succ_nsmul a (k+1),add_assoc]] at hc
    rw [Nat.cast_succ]
    linarith only [ih,hc]

theorem long_step_le {a : Site L} {b : ℝ} {f : Landscape L}
    (h : ∀ x, 2*f x - f (x+a) - f (x-a) ≤ b) (x : Site L) (k : ℕ) :
    f x - f (x+k•a) ≤ k * (f x - f (x+a)) + k*(k-1)*b/2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    linarith only [ih,first_step_le h x k]

theorem central_step_le {a : Site L} {b : ℝ} {f : Landscape L}
    (h : ∀ x, 2*f x - f (x+a) - f (x-a) ≤ b) (x : Site L) (k : ℕ) :
    2*f x - f (x+k•a) - f (x-k•a) ≤ k^2*b := by
  have h' (y : Site L) : 2*f y - f (y+ -a) - f (y- -a) ≤ b := by
    rw [sub_neg_eq_add,← sub_eq_add_neg]
    linarith only [h y]
  have ht := long_step_le h' x k
  rw [smul_neg,← sub_eq_add_neg,← sub_eq_add_neg x] at ht
  linarith only [ht,long_step_le h x k,mul_le_mul_of_nonneg_left (h x) (Nat.cast_nonneg (α := ℝ) k)]

def lineMean (n : ℕ) (a : Site L) (f : Landscape L) (x : Site L) :=
  (∑ i ∈ range n, f (x + i•a)) / n

theorem line_curvature {f : Landscape L} {b : ℝ} {n : ℕ} (hn : 0 < n) (a e : Site L)
    (h : ∀ x, 2*f x - f (x+e) - f (x-e) ≤ b) (x : Site L) :
    2*lineMean n a f x - lineMean n a f (x+e) - lineMean n a f (x-e) ≤ b := by
  rw [lineMean,lineMean,lineMean,← mul_div_assoc,← sub_div,← sub_div,div_le_iff₀ (by positivity),
    mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  have hh := sum_le_sum (s := range n) fun i _ => h (x+i•a)
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm] at hh
  simpa only [add_right_comm x e, show ∀ u, x-e+u = x+u-e by intro; abel] using hh

theorem line_center {f : Landscape L} {b : ℝ} {n : ℕ} (hb : 0 ≤ b)
    {a : Site L} (h : ∀ x, 2*f x - f (x+a) - f (x-a) ≤ b) (x : Site L)
    (i : ℕ) (hi : i ∈ range n) :
    2 * f x - f (x - (n/2)•a + i•a) - f (x + (n/2)•a - i•a) ≤ (n:ℝ)^2*b/4 := by
  have h' (k : ℕ) (hk : 2*k ≤ n) : 2*f x - f (x+k•a) - f (x-k•a) ≤ (n:ℝ)^2*b/4 := by
    apply (central_step_le h x k).trans
    rw [← div_mul_eq_mul_div]
    apply mul_le_mul_of_nonneg_right _ hb
    have hc : 2*(k:ℝ) ≤ n := by exact_mod_cast hk
    nlinarith
  have := mem_range.mp hi
  rcases le_total (n/2) i with he|he
  · have ht := h' (i-n/2) (by omega)
    rw [sub_nsmul a he] at ht
    rw [show x-(n/2)•a+i•a = x+(i•a+ -((n/2)•a)) by abel,
      show x+(n/2)•a-i•a = x-(i•a+ -((n/2)•a)) by abel]
    exact ht
  have ht := h' (n/2-i) (by omega)
  rw [sub_nsmul a he, show x-((n/2)•a+ -(i•a)) = x-(n/2)•a+i•a by abel,
    show x+((n/2)•a+ -(i•a)) = x+(n/2)•a-i•a by abel] at ht
  linarith only [ht]

theorem line_mean_cap {f : Landscape L} {b M : ℝ} {n : ℕ} (hn : 0 < n) (hb : 0 ≤ b)
    {a : Site L} (h : ∀ x, 2*f x - f (x+a) - f (x-a) ≤ b)
    (hm : ∀ x, lineMean n a f x ≤ M) (x : Site L) : f x ≤ M + n^2*b/8 := by
  have h₁ := hm (x - (n/2)•a)
  have h₂ := hm (x + (n/2)•a - (n-1)•a)
  rw [lineMean,div_le_iff₀ (by positivity)] at h₁ h₂
  rw [← sum_range_reflect] at h₂
  have he (i : ℕ) (hi : i ∈ range n) :
      f (x+(n/2)•a-(n-1)•a + (n-1-i)•a) = f (x+(n/2)•a - i•a) := by
    have := mem_range.mp hi
    rw [sub_nsmul a (show i ≤ n-1 by omega)]
    congr 1
    abel
  rw [sum_congr rfl he] at h₂
  have hh := sum_le_sum (s := range n) (line_center hb h x)
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul _ (_ : ℝ)] at hh
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  linarith only [h₁,h₂,hh]

def gridPt (L : ℕ) (p : ℕ × ℕ × ℕ) : Site L :=
  p.1 • step L 0 + p.2.1 • step L 1 + p.2.2 • step L 2

theorem grid_coord (p : ℕ × ℕ × ℕ) :
    gridPt L p 0 = p.1 ∧ gridPt L p 1 = p.2.1 ∧ gridPt L p 2 = p.2.2 := by
  simp [gridPt,step]

theorem grid_sum {n : ℕ} (hl : n ≤ L+3) (f : Site L → ℝ) :
    ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, f (gridPt L (i,j,k)) =
      ∑ x ∈ cube L n, f x := by
  let S := range n ×ˢ range n ×ˢ range n
  have hv (p : ℕ × ℕ × ℕ) (hp : p ∈ S) :
      (gridPt L p 0).val = p.1 ∧ (gridPt L p 1).val = p.2.1 ∧ (gridPt L p 2).val = p.2.2 := by
    simp only [S,mem_product,mem_range] at hp
    obtain ⟨h0,h1,h2⟩ := grid_coord (L := L) p
    rw [h0,h1,h2]
    exact ⟨ZMod.val_natCast_of_lt (hp.1.trans_le hl), ZMod.val_natCast_of_lt (hp.2.1.trans_le hl),
      ZMod.val_natCast_of_lt (hp.2.2.trans_le hl)⟩
  have hi : Set.InjOn (gridPt L) S := by
    intro p hp q hq he
    obtain ⟨h0,h1,h2⟩ := hv p hp
    rw [he] at h0 h1 h2
    have h := hv q hq
    exact Prod.ext (h0.symm.trans h.1) (Prod.ext (h1.symm.trans h.2.1) (h2.symm.trans h.2.2))
  have he : S.image (gridPt L) = cube L n := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨h0,h1,h2⟩ := hv p hp
      simp only [S,mem_product,mem_range] at hp
      rw [cube_mem]
      intro j
      fin_cases j
      · exact h0.trans_lt hp.1
      · exact h1.trans_lt hp.2.1
      · exact h2.trans_lt hp.2.2
    rw [card_image_of_injOn hi,cube_card hl]
    simp only [S,card_product,card_range]
    exact le_of_eq (by ring)
  rw [← he,sum_image hi, sum_product]
  exact sum_congr rfl fun i _ => (sum_product _ _ (fun p => f (gridPt L (i,p)))).symm

def cubeSum (n : ℕ) (f : Landscape L) (a : Site L) := ∑ x ∈ cube L n, f (x+a)

theorem grid_means {n : ℕ} (hl : n ≤ L+3) (f : Landscape L) (a : Site L) :
    lineMean n (step L 0) (lineMean n (step L 1) (lineMean n (step L 2) f)) a =
      cubeSum n f a / n^3 := by
  simp only [lineMean, ← sum_div,cubeSum,← grid_sum hl,gridPt,add_assoc,add_comm a]
  ring

theorem cube_mean_cap {f : Landscape L} {b M : ℝ} {n : ℕ} (hn : 0 < n) (hl : n ≤ L+3)
    (hb : 0 ≤ b) (h : ∀ j x, 2*f x - f (x+step L j) - f (x-step L j) ≤ b)
    (hm : ∀ a, cubeSum n f a ≤ M * n^3) (x : Site L) :
    f x ≤ M + 3*n^2*b/8 := by
  have hh (a : Site L) :
      lineMean n (step L 0) (lineMean n (step L 1) (lineMean n (step L 2) f)) a ≤ M := by
    rw [grid_means hl,div_le_iff₀ (by positivity)]
    exact hm a
  have hi := line_mean_cap hn hb (line_curvature hn _ _ (line_curvature hn _ _ (h 0))) hh
  have hj := line_mean_cap hn hb (line_curvature hn _ _ (h 1)) hi
  linarith only [line_mean_cap hn hb (h 2) hj x]

theorem diffuse_cube (n : ℕ) (r : ℝ) (f : Landscape L) (a : Site L) :
    cubeSum n (diffuse r f) a = diffuse r (cubeSum n f) a := by
  simp only [cubeSum,add_comm _ a,diffuse_shift r f a]
  simp only [diffuse,mulVec,dotProduct,cubeSum,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [add_comm]

theorem pointwise_cap {f : Landscape L} {r b M S : ℝ} {n : ℕ}
    (hn : 0 < n) (hl : n ≤ L+3) (hr : 0 < r)
    (h₀ : ∀ x, 0 ≤ f x) (hM : ∀ x, f x ≤ M) (h : ∀ x, (lap L *ᵥ f) x ≤ b)
    (hm : ∀ a, cubeSum n f a ≤ S * n^3) (x : Site L) :
    f x ≤ S + 3*n^2*(M/r)/8 + r*b := by
  apply (diffuse_low hr.le h x).trans
  refine add_le_add (cube_mean_cap hn hl (div_nonneg ((h₀ x).trans (hM x)) hr.le)
    (fun j y => diffuse_curvature hr h₀ hM y j) ?_ x) le_rfl
  intro a
  rw [diffuse_cube]
  exact (diffuse_mono hr.le (g := fun _ => S*n^3) hm a).trans (diffuse_const _ _ _).le

end BH

end

/-!
## Local on-site cost controls the mass of every translated dyadic cube
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def across (f : Field L N) (x y : Site L) :=
  ∑ i, ∑ X, (f (Function.update X i y) - f (Function.update X i x))^2

theorem thermal_hop (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :
    volume L * (total (extH N g w) β * oneBody N g β w x y) =
    ∑ m : Fock L N, ∑ i, ∑ X,
      halfCol g β w m (Function.update X i x) * halfCol g β w m (Function.update X i y) := by
  rw [oneBody,meanOp_factor]
  rw [mul_inv_cancel_left₀ (total_pos (ext_symm _ _ _) β).ne',Matrix.trace,mul_sum]
  exact sum_congr rfl fun m _ => hop_pair (thermal (extH N g w) (β/2) |>.col m)
    (thermal (extH N g w) (β/2) |>.col m) x y

theorem thermal_across (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :
    ∑ m : Fock L N, across (halfCol g β w m) x y =
    volume L * (total (extH N g w) β * spread N g β w x y) := by
  rw [spread,occupationMean,occupationMean,mul_sub,mul_add,mul_sub,mul_add,
    mul_left_comm _ 2,mul_left_comm (volume L) 2,thermal_hop,thermal_hop,thermal_hop]
  simp only [across,mul_sum,← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem moved_update (f : Field L N) (X : Labels L N) (i : Fin N) (x a : Site L) :
    moved f a (Function.update X i x) =
      f (Function.update (X + fun _ => a) i (x+a)) := by
  rw [Function.update_add,Function.update_eq_self]
  rfl

theorem moved_grad (f : Field L N) (n : ℕ) (a : Site L) (j : Axis) :
    volume L * (∑ i, localGrad n j i (moved f a)) =
    ∑ x, if internalEdge n j x then across f (x+a) (x+a+step L j) else 0 := by
  have he (X : Labels L N) (i : Fin N) (x : Site L) :
      Function.update X i x + delta i j = Function.update X i (x+step L j) := by
    have h := update_add (Function.update X i x) i (step L j)
    rw [Function.update_self, Function.update_idem] at h
    exact h.symm
  rw [mul_sum,← sum_filter]
  unfold across
  rw [sum_comm (s := univ.filter _)]
  refine sum_congr rfl fun i _ => ?_
  rw [localGrad,sum_update i,sum_comm]
  simp only [Function.update_self,he,moved_update,add_right_comm _ (step L j) a,
    sum_ite_irrel,sum_const_zero,← sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_back _ (fun _ => a)]
  simp only [sub_add_cancel]

theorem moved_second_form (f : Field L N) (n : ℕ) (a : Site L) :
    volume L * secondForm (boxLap L n) (moved f a) =
    ∑ j, ∑ x, if internalEdge n j x then across f (x+a) (x+a+step L j) else 0 := by
  rw [second_boxLap,mul_sum]
  exact sum_congr rfl fun j _ => moved_grad f n a j

def edgeSum (n : ℕ) (F : Site L → Site L → ℝ) (a : Site L) :=
  ∑ j, ∑ x, if internalEdge n j x then F (x+a) (x+a+step L j) else 0

theorem thermal_internal (N n : ℕ) (g β : ℝ) (w : Landscape L) (a : Site L) :
    ∑ m : Fock L N, secondForm (boxLap L n) (moved (halfCol g β w m) a) =
    total (extH N g w) β * edgeSum n (spread N g β w) a := by
  apply mul_left_cancel₀ (volume_pos L).ne'
  rw [mul_sum,edgeSum]
  simp only [moved_second_form,← sum_filter,mul_sum,← thermal_across]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem edge_sides {F : Site L → Site L → ℝ} (hf : ∀ x y, F x y = F y x)
    (hp : ∀ x y, 0 ≤ F x y) {n : ℕ} (hl : n ≤ L+3) (a : Site L) (j : Axis) :
    2 * (∑ x, if internalEdge n j x then F (x+a) (x+a+step L j) else 0) ≤
      ∑ x ∈ cube L n, (F (x+a) (x+a+step L j) + F (x+a) (x+a-step L j)) := by
  rw [two_mul,sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2.1)
      (fun _ _ _ => hp _ _)
  rw [← Equiv.sum_comp (Equiv.subRight (step L j))]
  have he (x : Site L) :
      F (x-step L j+a) (x-step L j+a+step L j) = F (x+a) (x+a-step L j) := by
    rw [hf,show x-step L j+a+step L j = x+a by abel,show x-step L j+a = x+a-step L j by abel]
  simp only [show ∀ x, (Equiv.subRight (step L j)) x = x-step L j from fun _ => rfl,he,← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun x hx =>
    ((back_iff x hl j).mp (mem_filter.mp hx).2).1) (fun _ _ _ => hp _ _)

theorem edgeSum_le (N : ℕ) (g β : ℝ) (w : Landscape L) {n : ℕ} (hl : n ≤ L+3)
    (a : Site L) : edgeSum n (spread N g β w) a + g*cubeSum n (contactMean N g β w) a ≤
    cubeSum n (siteCost N g β w) a := by
  have hs (x y) : spread N g β w x y = spread N g β w y x := by
    rw [spread,spread,oneBody_symm,add_comm]
  have he := sum_le_sum (s := univ) fun j _ => edge_sides hs (spread_pos _ _ _ _) hl a j
  rw [← mul_sum,sum_comm (s := (univ : Finset Axis)) (t := cube L n)] at he
  simp only [cubeSum,siteCost,sum_add_distrib,← sum_div,← mul_sum]
  simp only [sum_add_distrib] at he
  unfold edgeSum
  linarith only [he]

theorem thermal_cube_mass (N n : ℕ) (g β : ℝ) (w : Landscape L) (a : Site L) :
    ∑ m : Fock L N, boxMass (cube L n) (moved (halfCol g β w m) a) =
      total (extH N g w) β * cubeSum n (occupationMean N g β w) a := by
  simp only [boxMass,moved_sum]
  simp only [localN,moved_pop]
  simp only [pop,sum_mul,cubeSum,occupationMean,
    oneBody,number,meanOp_diag,mul_sum,testAvg_eq]
  rw [sum_comm (s := cube L n)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem thermal_cube_pairs (N n : ℕ) (g β : ℝ) (w : Landscape L) (a : Site L) :
    ∑ m : Fock L N, boxPairs (cube L n) (moved (halfCol g β w m) a) =
      total (extH N g w) β * cubeSum n (contactMean N g β w) a := by
  simp only [boxPairs,moved_sum]
  simp only [localPairs,moved_pop]
  simp only [pop,sum_mul,cubeSum,
    contactMean,mul_sum,testAvg_eq]
  rw [sum_comm (s := cube L n)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem moved_total (N : ℕ) (g β : ℝ) (w : Landscape L) (a : Site L) :
    ∑ m : Fock L N, mass (moved (halfCol g β w m) a) = total (extH N g w) β := by
  rw [← halfCol_mass]
  exact sum_congr rfl fun m _ =>
    Equiv.sum_comp (Equiv.addRight (fun _ : Fin N => a)) (fun X => halfCol g β w m X ^ 2)

theorem sharp_tangent {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/2^26)
    {k : ℕ} (hl : 2^k ≤ L+3) (f : Field L N) (r : ℝ) :
    g * ((999999/1000000) * (2*r*boxMass (cube L (2^k)) f - r^2*mass f) -
        boxMass (cube L (2^k)) f) ≤
    ((2^k:ℕ):ℝ)^3 * (g * boxPairs (cube L (2^k)) f + secondForm (boxLap L (2^k)) f) := by
  have hp : 0 < 3/2 * g := by positivity
  have hq := quad_dyadic_wide N hp (by linarith) k hl f
  have hc : (999999:ℝ)/1000000 ≤ dyadCoeff (2^k) (3/2 * g) := by
    linarith only [hg',(dyadCoeff_bounds hp (by positivity : 0 < (2:ℕ)^k)).1]
  have hn : 0 ≤ secondCount (2^k) f := sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have ht : 2*r * boxMass (cube L (2^k)) f - r^2 * mass f ≤ secondCount (2^k) f := by
    simp only [boxMass,mass,secondCount,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun X _ => ?_
    linarith only [mul_nonneg (sq_nonneg (localN (cube L (2^k)) X-r)) (sq_nonneg (f X))]
  unfold cubicCost at hq
  have he := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 999999/1000000 by norm_num)).trans
      (mul_le_mul_of_nonneg_right hc hn)) hg.le
  linarith only [he,hq]

theorem thermal_tangent (N : ℕ) {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/2^26)
    {k : ℕ} (hl : 2^k ≤ L+3) (β : ℝ) (w : Landscape L) (a : Site L) (r : ℝ) :
    g * ((999999/1000000) * (2*r*cubeSum (2^k) (occupationMean N g β w) a - r^2) -
        cubeSum (2^k) (occupationMean N g β w) a) ≤
    ((2^k:ℕ):ℝ)^3 * cubeSum (2^k) (siteCost N g β w) a := by
  have hh := sum_le_sum (s := univ) fun (m : Fock L N) _ =>
    sharp_tangent hg hg' hl (moved (halfCol g β w m) a) r
  simp only [← mul_sum, sum_sub_distrib,sum_add_distrib,thermal_cube_mass,thermal_cube_pairs,
    moved_total,thermal_internal] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left (edgeSum_le N g β w hl a) (by positivity))
  apply le_of_mul_le_mul_left _ (total_pos (ext_symm N g w) β)
  linarith only [hh]

end BH

end

/-!
## Small-cube maximum principle and contraction of local density estimates
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem cube_lap (n : ℕ) (f : Landscape L) (a : Site L) :
    ∑ x ∈ cube L n, (lap L *ᵥ f) (x+a) = (lap L *ᵥ cubeSum n f) a := by
  simp only [lap_vec,sum_sub_distrib, ← mul_sum,cubeSum]
  rw [sum_comm (s := cube L n)]
  simp only [sum_add_distrib,add_assoc,add_sub_assoc]

theorem lap_at_maximum {f : Landscape L} {a : Site L} (hm : ∀ x, f x ≤ f a) :
    0 ≤ (lap L *ᵥ f) a := by
  rw [lap_vec,sub_nonneg]
  apply (sum_le_sum fun j _ => add_le_add (hm (a+step L j)) (hm (a-step L j))).trans
  simp only [sum_const,card_univ,nsmul_eq_mul,Axis,Fintype.card_fin,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem local_maximum {n : ℕ} (hl : n ≤ L+3) {f d : Landscape L}
    {u v : ℝ} (hd : ∀ x, (lap L *ᵥ f) x/2 + d x ≤ u*f x + v)
    {a : Site L} (hm : ∀ x, cubeSum n f x ≤ cubeSum n f a) :
    cubeSum n d a ≤ u*cubeSum n f a + n^3*v := by
  have hh := sum_le_sum (s := cube L n) fun x _ => hd (x+a)
  rw [sum_add_distrib,← sum_div,cube_lap,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    cube_card hl,Nat.cast_pow] at hh
  exact (le_add_of_nonneg_left (div_nonneg (lap_at_maximum hm) (by norm_num))).trans hh

theorem cap_arithmetic {m g ρ X C M : ℝ}
    (hg : 0 < g) (hp : 0 < ρ) (hm : 0 < m) (hM : 0 ≤ M)
    (hh : 580 ≤ m*ρ) (hx : 0 ≤ X)
    (hl : g * (999999/1000000 * (2*(m*ρ)*X - (m*ρ)^2) - X) ≤ m*C)
    (hu : C ≤ 1003/1000 * (g*ρ)*X + m*(g*ρ/10^7 * (ρ+M))) :
    X ≤ (10048/10000*ρ + M/10^6) * m := by
  apply le_of_mul_le_mul_left _ (mul_pos hm (mul_pos hg hp))
  have ht := mul_le_mul_of_nonneg_right hh (mul_nonneg hg.le hx)
  linarith only [hl,mul_le_mul_of_nonneg_left hu hm.le,ht,
    show 0 ≤ g*m^2*ρ^2 by positivity,show 0 ≤ g*m^2*ρ*M by positivity]

theorem cube_cap {g β ρ M : ℝ} (hg : 0 < g) (hg' : g ≤ 1/2^26) (hb : 0 < β)
    (hp : 0 < ρ) (hM : 0 ≤ M) {k : ℕ} (hl : 2^k ≤ L+3)
    (hn : 580 ≤ ((2^k:ℕ):ℝ)^3*ρ) (w : Landscape L)
    (hd : ∀ x, (lap L *ᵥ occupationMean N g β w) x / 2 + siteCost N g β w x ≤
      1003/1000 * (g*ρ) * occupationMean N g β w x + g*ρ/10^7 * (ρ+M))
    (a : Site L) : cubeSum (2^k) (occupationMean N g β w) a ≤
      (10048/10000*ρ + M/10^6) * ((2^k:ℕ):ℝ)^3 := by
  obtain ⟨b,_,hm⟩ := exists_max_image univ (cubeSum (2^k) (occupationMean N g β w))
    univ_nonempty
  apply (hm a (mem_univ _)).trans
  exact cap_arithmetic hg hp (by positivity) hM hn
    (sum_nonneg fun _ _ => occupationMean_pos _ _ hb.le _ _)
    (thermal_tangent N hg hg' hl β w b _) (local_maximum hl hd (fun x => hm x (mem_univ _)))

theorem density_arithmetic {ρ M Y : ℝ} (hp : 0 < ρ) (hM : 0 ≤ M)
    (h : Y ≤ 10048/10000 * ρ + M/10^6 + (3/8)*(1000/400^2)*Y +
      (2/1000) * (1003/1000 * Y + (ρ+M)/10^7)) :
    Y ≤ 10095/10000 * ρ + M/10^5 := by
  linarith only [hp,hM,h]

variable {g h : ℝ}

theorem Scale.fine_cube (s : Scale L N g h) (hl : h ≤ L+3) :
    ∃ k : ℕ, 2^k ≤ L+3 ∧ 580 ≤ ((2^k:ℕ):ℝ)^3 * rho L N ∧ ((2^k:ℕ):ℝ) ≤ h/400 := by
  obtain ⟨k,hk,ha⟩ := exists_nat_pow_near (show (1:ℝ) ≤ h/400 by linarith only [s.size])
    (show (1:ℝ) < 2 by norm_num)
  rw [pow_succ] at ha
  refine ⟨k,?_,?_,?_⟩
  · exact_mod_cast (show (2:ℝ)^k ≤ L+3 by linarith only [hk,s.pos,hl])
  · have hh : h ≤ 800*(2:ℝ)^k := by linarith only [ha]
    push_cast
    linarith only [s.bulk,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.pos.le hh 3) s.ρ.le]
  · push_cast
    exact hk

theorem Scale.density_step (s : Scale L N g h) (hl : h ≤ L+3) {j : ℕ}
    {β M : ℝ} (hb : 2^17 ≤ β*(g*rho L N)) (w : Landscape L)
    (hw : ∀ x, -(g*rho L N/10000) ≤ w x)
    (hi : increment j g β w ≤ 1001/1000 * (g*rho L N))
    (hM : ∀ y, occupationMean j g β w y ≤ M) (x : Site L) :
    occupationMean (j+1) g β w x ≤ 10095/10000 * rho L N + M/10^5 := by
  have hu := mul_pos s.coupling s.ρ
  have hp : 0 < β := pos_of_mul_pos_left (by linarith only [hb] : 0 < β*(g*rho L N)) hu.le
  have hn := (occupationMean_pos _ _ hp.le _ _).trans (hM x)
  let f := occupationMean (j+1) g β w
  have hd (x : Site L) : (lap L *ᵥ f) x/2 + siteCost (j+1) g β w x ≤
      1003/1000*(g*rho L N)*f x + g*rho L N/10^7*(rho L N+M) := by
    have hh := removal_bound s.coupling.le hu w hw (sq_nonneg h) s.identity.le hb hM hi x
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (s.return_small hl x) le_rfl) (div_nonneg hu.le (by norm_num))))
  obtain ⟨k,hk,hm,ht⟩ := s.fine_cube hl
  have hc := cube_cap s.coupling s.small hp s.ρ hn hk hm w hd
  obtain ⟨a,_,ha⟩ := exists_max_image univ f univ_nonempty
  have hv (y) := ha y (mem_univ _)
  have h₀ (y) : 0 ≤ f y := occupationMean_pos _ _ hp.le _ _
  have hd' (y) : (lap L *ᵥ f) y ≤
      2*(1003/1000*(g*rho L N)*f a + g*rho L N/10^7*(rho L N+M)) := by
    linarith only [hd y,siteCost_pos (j+1) s.coupling.le hp.le w y,
      mul_le_mul_of_nonneg_left (hv y) hu.le]
  have hh := s.pos
  have hr : 0 < h^2/1000 := by positivity
  have hq := pointwise_cap (by positivity) hk hr h₀ hv hd' hc a
  apply (hv x).trans
  apply density_arithmetic s.ρ hn
  apply hq.trans
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · rw [mul_div_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2)
        (show (0:ℝ) ≤ 3 by norm_num))
      (div_nonneg (div_nonneg (h₀ a) hr.le) (by norm_num))) ?_
    exact le_of_eq (by field_simp)
  exact le_of_eq (by
    linear_combination (2/1000 * (1003/1000*f a + (rho L N+M)/10^7)) * s.identity)

end BH

end

/-!
## Uniform one-site density cap and free-energy comparison in external fields
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

variable {g h β : ℝ}

theorem Scale.half_insert (s : Scale L N g h) (hl : 2*h ≤ L+3)
    (hb : 2^18*h^2 ≤ β) (w : Landscape L) (hw : ∀ x, |w x| ≤ g*rho L N / 100000)
    {j : ℕ} (hj : N ≤ 2*j) (hj' : j ≤ N) :
    increment j g β w ≤ 1001/1000 * (g*rho L N) := by
  have hv := volume_pos L
  have hρ : rho L j ≤ rho L N := by
    apply le_of_mul_le_mul_right _ hv
    rw [rho_volume,rho_volume]
    exact_mod_cast hj'
  have hρ' : rho L N ≤ 2*rho L j := by
    apply le_of_mul_le_mul_right _ hv
    rw [mul_assoc,rho_volume,rho_volume]
    exact_mod_cast hj
  have hn := s.number
  obtain ⟨k,hk⟩ := scale_exists (by omega : 0 < j) s.coupling s.small (hρ.trans s.density)
  have h₁ := mul_le_mul_of_nonneg_left hρ s.coupling.le
  have h₂ := mul_le_mul_of_nonneg_left hρ' s.coupling.le
  have hs : k^2 ≤ 2*h^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos s.coupling hk.ρ)
    linarith only [s.identity,hk.identity,mul_le_mul_of_nonneg_right h₂ (sq_nonneg h)]
  have ht : k ≤ L+3 := by
    apply le_trans _ hl
    apply le_of_sq_le_sq _ (by linarith only [s.pos])
    linarith only [hs,sq_nonneg h]
  have hβ : 2^17*k^2 ≤ β := by linarith only [hb,hs]
  apply le_trans (hk.increment_le ht hβ w fun x => by linarith only [hw x,h₂])
  linarith only [h₁]

theorem Scale.mass_size (s : Scale L N g h) (hl : h ≤ L+3) :
    1 ≤ rho L N * (N:ℝ)^2 := by
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.pos.le hl 3) s.ρ.le
  rw [← BH.volume_eq,rho_volume] at hh
  have hg : g ≤ 1 := by linarith only [s.small]
  have hn : h ≤ N := by
    rw [← s.higher]
    exact (mul_le_of_le_one_right (mul_pos s.ρ (pow_pos s.pos 3)).le hg).trans hh
  rw [← s.identity,mul_assoc]
  exact le_trans (mul_le_of_le_one_left (mul_pos s.ρ (pow_pos s.pos 2)).le hg)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.pos.le hn 2) s.ρ.le)

theorem shrink_step (k N : ℕ) {ρ : ℝ} (hp : 0 < ρ) :
    10095/10000*ρ + (10096/10000*ρ + N/(k+1:ℝ)^4)/10^5 ≤
    10096/10000*ρ + N/((k:ℝ)+1+1)^4 := by
  have hh : (N:ℝ)/(k+1:ℝ)^4 / 10^5 ≤ N/((k:ℝ)+1+1)^4 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hs := pow_le_pow_left₀ (by positivity) (show (k:ℝ)+1+1 ≤ 2*(k+1:ℝ) by
      linarith [Nat.cast_nonneg (α := ℝ) k]) 4
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) N),
      show (0:ℝ) ≤ N*(k+1:ℝ)^4 by positivity]
  linarith only [hp,hh]

theorem Scale.shrink_end (s : Scale L N g h) (hl : h ≤ L+3) :
    (N:ℝ)/(((N/2:ℕ):ℝ)+1)^4 ≤ rho L N/10000 := by
  have hp : (0:ℝ) < N := by exact_mod_cast s.number
  have hc : (N:ℝ) ≤ 2*(((N/2:ℕ):ℝ)+1) := by
    exact_mod_cast (by omega : N ≤ 2*(N/2+1))
  have hd : 160000 ≤ rho L N * (N:ℝ)^3 := by
    linarith only [s.many hl,mul_le_mul_of_nonneg_right (s.mass_size hl) hp.le]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right hd hp.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hc 4) s.ρ.le]

theorem Scale.density_iter (s : Scale L N g h) (hl : 2*h ≤ L+3)
    (hb : 2^18*h^2 ≤ β) (w : Landscape L) (hw : ∀ x, |w x| ≤ g*rho L N / 100000)
    {j : ℕ} (hj : N ≤ 2*j) (k : ℕ) (hk : j+k ≤ N) (x : Site L) :
    occupationMean (j+k) g β w x ≤ 10096/10000*rho L N + N/(k+1:ℝ)^4 := by
  have hu := mul_pos s.coupling s.ρ
  have hx : 2^17 ≤ β*(g*rho L N) := by
    linarith only [mul_le_mul_of_nonneg_right hb hu.le,s.identity]
  induction k generalizing x with
  | zero =>
    have hp : 0 < β := pos_of_mul_pos_left (by linarith only [hx] : 0 < β*(g*rho L N)) hu.le
    have hh := single_le_sum (f := occupationMean (j+0) g β w)
      (fun y _ => occupationMean_pos _ _ hp.le _ y) (mem_univ x)
    rw [occupationMean_sum] at hh
    simp only [Nat.cast_zero,zero_add,one_pow,div_one]
    linarith only [hh,show ((j+0:ℕ):ℝ) ≤ N by exact_mod_cast hk,s.ρ]
  | succ k ih =>
    have hi := s.half_insert hl hb w hw (by omega : N ≤ 2*(j+k)) (by omega)
    have ha (y) : -(g*rho L N/10000) ≤ w y := by
      linarith only [hu,(abs_le.mp (hw y)).1]
    rw [Nat.cast_succ]
    exact (s.density_step (by linarith only [hl,s.pos]) hx w ha hi
      (ih (by omega)) x).trans (shrink_step k N s.ρ)

/-- Uniform one-site bound in any weak external field. -/
theorem Scale.field_density (s : Scale L N g h) (hl : 2*h ≤ L+3)
    (hb : 2^18*h^2 ≤ β) (w : Landscape L) (hw : ∀ x, |w x| ≤ g*rho L N / 100000)
    (x : Site L) : occupationMean N g β w x ≤ 101/100 * rho L N := by
  have hh := s.density_iter hl hb w hw (by omega : N ≤ 2*(N-N/2)) (N/2) (by omega) x
  rw [Nat.sub_add_cancel (by omega : N/2 ≤ N)] at hh
  linarith only [hh,s.ρ,s.shrink_end (by linarith only [hl,s.pos])]

theorem field_linear (N : ℕ) (g β : ℝ) (w v : Landscape L) :
    testAvg (N := N) g β w (countW v) = ∑ x, v x * occupationMean N g β w x := by
  simp only [occupationMean,oneBody,number,meanOp_diag,testAvg_diag,countW,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Scale.field_use (s : Scale L N g h) (hl : 2*h ≤ L+3)
    (hb : 2^18*h^2 ≤ β) (w : Landscape L) (hw : ∀ x, |w x| ≤ g*rho L N / 100000)
    (v : Landscape L) (hv : ∀ x, 0 ≤ v x) :
    testAvg (N := N) g β w (countW v) ≤ 101/100 * rho L N * ∑ x, v x := by
  rw [field_linear,mul_comm (101/100 * rho L N),sum_mul]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (s.field_density hl hb w hw x) (hv x)

theorem Scale.field_gap (s : Scale L N g h) (hl : 2*h ≤ L+3)
    (hb : 2^18*h^2 ≤ β) (w : Landscape L) (hw : ∀ x, |w x| ≤ g*rho L N / 100000)
    (v : Landscape L) (hv : ∀ x, 0 ≤ v x) :
    pot (extH N g (w+v)) β - pot (extH N g w) β ≤ 101/100 * rho L N * ∑ x, v x := by
  have hh := s.pos
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  apply (pot_comparison (ext_symm N g w) (ext_symm N g (w+v)) hp).trans
  have he : extH N g (w+v) - extH N g w = diagonal (countW v) := by
    rw [ext_field N g (w+v),ext_field N g w]
    have hc : countW (N := N) (w+v) = (fun m => countW w m + countW v m) := by
      ext m
      simp only [countW, Pi.add_apply,add_mul,sum_add_distrib]
    rw [hc,← diagonal_add]
    abel
  rw [he]
  exact s.field_use hl hb w hw v hv

end BH

end

/-!
## A removal estimate on the complement of the smoothed donor
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ} {g β h : ℝ}

theorem Scale.previous_density (s : Scale L (N+1) g h) (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    (w : Landscape L) (hw : ∀ x, |w x| ≤ g*rho L (N+1)/100000) (x : Site L) :
    occupationMean N g β w x ≤ 2*rho L (N+1) := by
  have hl' : h ≤ L+3 := by linarith only [hl,s.pos]
  have hN : 1 ≤ N := by
    have hh := s.many hl'
    by_contra h
    rw [show N = 0 by omega] at hh
    norm_num at hh
  let k := (N+1)/2-1
  have he := s.density_iter hl hb w hw (by unfold k; omega : N+1 ≤ 2*(N-k))
    k (by unfold k;omega) x
  rw [Nat.sub_add_cancel (by unfold k;omega : k ≤ N)] at he
  have hh := s.shrink_end hl'
  have hx : (((N+1)/2:ℕ):ℝ)+1 ≤ 2*((k:ℝ)+1) := by
    exact_mod_cast (by unfold k;omega : (N+1)/2+1 ≤ 2*(k+1))
  have hm : ((N+1:ℕ):ℝ)/((k:ℝ)+1)^4 ≤
      16*(((N+1:ℕ):ℝ)/((((N+1)/2:ℕ):ℝ)+1)^4) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hx 4) (Nat.cast_nonneg (α := ℝ) (N+1))]
  linarith only [he,hh,hm,s.ρ]

theorem reverse_cross (N : ℕ) (g : ℝ) (w : Landscape L) {r : ℝ} (hr : 0 ≤ r)
    (hs : r ≤ β) (x y : Site L) :
    0 ≤ (thermal (extH N g w) (β-r) *
      (ann N x * thermal (extH (N+1) g w) r * (ann N y)ᵀ)).trace := by
  refine sum_nonneg fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply]
  refine sum_nonneg fun j _ => mul_nonneg (thermal_ext_nonneg g w (sub_nonneg.mpr hs) i j) ?_
  rw [Matrix.mul_apply]
  refine sum_nonneg fun z _ => mul_nonneg ?_ (ann_nonneg _ _ _)
  rw [Matrix.mul_apply]
  exact sum_nonneg fun _ _ => mul_nonneg (ann_nonneg _ _ _) (thermal_ext_nonneg g w hr _ _)

theorem reverse_diff (N : ℕ) (g : ℝ) (w : Landscape L) {r : ℝ} (hr : 0 ≤ r)
    (hs : r ≤ β) (x y : Site L) :
    reverseMass (extH (N+1) g w) (extH N g w) (ann N x - ann N y) β r ≤
    reverseMass (extH (N+1) g w) (extH N g w) (ann N x) β r +
      reverseMass (extH (N+1) g w) (extH N g w) (ann N y) β r := by
  rw [reverseMass,reverseMass,reverseMass,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (total_pos (ext_symm _ _ _) _).le)
  simp only [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub]
  linarith only [reverse_cross N g w hr hs x y,reverse_cross N g w hr hs y x]

def spreadRate (N : ℕ) (g β : ℝ) (w : Landscape L) (x y : Site L) :=
  bodyRate N g β w x x + bodyRate N g β w y y -
    (bodyRate N g β w x y + bodyRate N g β w y x)

theorem removal_difference (N : ℕ) (g : ℝ) (hb : 0 < β) (w : Landscape L)
    (r μ : ℝ) (x y : Site L) :
    (β-r) * (spreadRate N g β w x y - μ*spread (N+1) g β w x y) ≤
    Real.exp (β*increment N g β w - (β-r)*μ) *
      reverseMass (extH (N+1) g w) (extH N g w) (ann N x - ann N y) β r := by
  have hh := Gibbs_remove (ext_symm (N+1) g w) (ext_symm N g w) (ann N x-ann N y) hb r μ
  let f := meanOp (N+1) g β w
  have he : (ann N x-ann N y) * extH (N+1) g w -
      extH N g w * (ann N x-ann N y) = changeOne N g w x-changeOne N g w y := by
    rw [Matrix.sub_mul,Matrix.mul_sub,changeOne,changeOne]
    abel
  rw [he] at hh
  have h₁ : f ((ann N x-ann N y)ᵀ * (ann N x-ann N y)) =
      spread (N+1) g β w x y := by
    simp only [f,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,cre_ann,map_sub]
    have hs := oneBody_symm (N+1) g β w x y
    unfold spread occupationMean oneBody
    unfold oneBody at hs
    linarith only [hs]
  have h₂ : f ((ann N x-ann N y)ᵀ * (changeOne N g w x-changeOne N g w y)) =
      spreadRate N g β w x y := by
    simp only [f,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,map_sub,spreadRate,bodyRate]
    ring
  change (1-(β-r)*μ)*f _ + (β-r)*f _ ≤ _ at hh
  rw [h₁,h₂] at hh
  unfold increment
  linarith only [hh,spread_pos (N+1) g β w x y]

theorem Scale.reverse_site (s : Scale L (N+1) g h) (hl : 2*h ≤ L+3)
    (hb : 2^18*h^2 ≤ β) (w : Landscape L) (hw : ∀ x, 0 ≤ w x)
    (hw' : ∀ x, |w x| ≤ g*rho L (N+1)/100000) (x : Site L) :
    reverseMass (extH (N+1) g w) (extH N g w) (ann N x) β (h^2) ≤ 3*rho L (N+1) := by
  have ht : h^2 ≤ β := by linarith only [sq_nonneg h,hb]
  have he := reverse_bound (ω := 0) s.coupling.le w (fun z => by rw [neg_zero];exact hw z)
    (sq_nonneg h) ht (s.previous_density hl hb w hw') x
  rw [zero_mul,Real.exp_zero,one_mul] at he
  have hh : 1/volume L ≤ 1/h^3 := by
    apply one_div_le_one_div_of_le (pow_pos s.pos 3)
    rw [BH.volume_eq]
    exact pow_le_pow_left₀ s.pos.le (by linarith only [s.pos,hl]) _
  have hv : 5/h^3 ≤ rho L (N+1) :=
    (div_le_iff₀ (pow_pos s.pos 3)).mpr (by linarith only [s.bulk])
  have hr := walk_return x s.pos le_rfl
  simp only [div_eq_mul_inv] at hh hv hr
  linarith only [he,hh,hv,hr,inv_pos.mpr (pow_pos s.pos 3)]

theorem Scale.diff_rate (s : Scale L (N+1) g h) (hl : 2*h ≤ L+3)
    (hb : 2^18*h^2 ≤ β) (w : Landscape L) (hw : ∀ x, 0 ≤ w x)
    (hw' : ∀ x, |w x| ≤ g*rho L (N+1)/100000) (x y : Site L) :
    spreadRate N g β w x y ≤
      11/10*(g*rho L (N+1))*spread (N+1) g β w x y +
      (g*rho L (N+1))/10000 * rho L (N+1) := by
  let u := g*rho L (N+1)
  have ht : h^2 < β := by linarith only [pow_pos s.pos 2,hb]
  have hβ := (pow_pos s.pos 2).trans ht
  have hu : 0 < u := mul_pos s.coupling s.ρ
  have he := s.half_insert hl hb w hw' (j := N) (by
    have hh := s.many (by linarith only [hl,s.pos])
    by_contra h
    rw [show N = 0 by omega] at hh
    norm_num at hh) (Nat.le_succ _)
  have he' : 2^18 ≤ β*u := by
    unfold u
    linarith only [mul_le_mul_of_nonneg_right hb hu.le,s.identity]
  have hx : Real.exp (β*increment N g β w - (β-h^2)*(11/10*u)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    unfold u at *
    linarith only [he',mul_le_mul_of_nonneg_left he hβ.le,s.identity]
  have hh := (reverse_diff N g w (sq_nonneg h) ht.le x y).trans
    (add_le_add (s.reverse_site hl hb w hw hw' x) (s.reverse_site hl hb w hw hw' y))
  have hk := removal_difference N g hβ w (h^2) (11/10*u) x y
  have hc := hk.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
  have hy := hc.trans (mul_le_of_le_one_left (by have := s.ρ;positivity) hx)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  unfold u at *
  linarith only [hy,s.ρ,mul_le_mul_of_nonneg_right he' s.ρ.le,
    congrArg (· * rho L (N+1)) s.identity]

theorem block_diff (f : Site L → Site L → ℝ) (t : ℝ) :
    blockSum (walk L t) (fun x y => f x x + f y y - (f x y + f y x)) =
      2*((∑ x, f x x) - blockSum (walk L t) f) := by
  have hh := blockSum_rev (walk_T L t) f
  have hi : blockSum (walk L t) (fun x y => f x x) = ∑ x, f x x := by
    simp only [blockSum_eq,← sum_mul,walk_row,one_mul]
  have hj : blockSum (walk L t) (fun x y => f y y) = ∑ y, f y y := by
    rw [blockSum_rev (walk_T L t) (fun x _ => f x x)]
    exact hi
  simp only [blockSum_eq,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at hi hj hh ⊢
  linarith only [hi,hj,hh]

theorem block_spread (N : ℕ) (g β : ℝ) (w : Landscape L) (t : ℝ) :
    blockSum (walk L t) (spread N g β w) =
      2*(N - blockSum (walk L t) (oneBody N g β w)) := by
  have he := block_diff (oneBody N g β w) t
  rw [oneBody_trace] at he
  rw [← he]
  congr 1
  ext x y
  rw [spread,occupationMean,occupationMean,two_mul,oneBody_symm _ _ _ _ y x]

theorem Scale.smooth_rate {g h β : ℝ} (s : Scale L (N+1) g h) (hl : 2*h ≤ L+3)
    (hb : 2^18*h^2 ≤ β) (w : Landscape L) (hw : ∀ x, 0 ≤ w x)
    (hw' : ∀ x, |w x| ≤ g*rho L (N+1)/100000) {t : ℝ} (ht : 0 ≤ t) :
    (∑ x, bodyRate N g β w x x) - blockSum (walk L t) (bodyRate N g β w) ≤
      11/10*(g*rho L (N+1)) * (t * meanK (N+1) g β w) +
      (g*rho L (N+1))/20000 * (N+1:ℕ) := by
  have hh := blockSum_mono (walk_nonneg ht) (s.diff_rate hl hb w hw hw')
  have h₁ : blockSum (walk L t) (fun _ _ => rho L (N+1)) = (N+1:ℕ) := by
    simp only [blockSum_eq,← sum_mul,walk_row,one_mul,sum_const,card_univ,nsmul_eq_mul]
    exact (mul_comm _ _).trans (rho_volume _ _)
  rw [blockSum_factor _ (spread (N+1) g β w) (fun _ _ => rho L (N+1)),h₁,block_spread] at hh
  unfold spreadRate at hh
  rw [block_diff] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (block_floor (N+1) g β w t)
    (mul_pos s.coupling s.ρ).le]

end BH

end

/-!
## Particle and contact bounds for packets and heat averages
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem count_hops (N : ℕ) (L : ℕ) :
    ∑ x : Site L, hop N x x = (N : ℝ) • 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.sum_apply,number,Matrix.diagonal_apply_eq,← Nat.cast_sum,
      occupation_sum,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one]
  simp [number,h,Matrix.sum_apply]

theorem triple_mid (N : ℕ) (g β : ℝ) (w : Landscape L) (i j : Site L) :
    ∑ x, triple N g β w i x x j = N*oneBody (N+1) g β w i j := by
  unfold triple
  rw [← map_sum,← Matrix.mul_sum,← Matrix.sum_mul,count_hops,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_smul,cre_ann,map_smul]
  rfl

theorem triple_diag (N : ℕ) (g β : ℝ) (w : Landscape L) (x i : Site L) :
    triple N g β w i x x i = triple N g β w x i i x := by
  unfold triple
  have he := congrArg Matrix.transpose (hop_ann_right N x i x)
  rw [transpose_mul,transpose_mul,hop_transpose,hop_transpose] at he
  rw [← Matrix.mul_assoc,← he,Matrix.mul_assoc,hop_ann_right N i x i]

theorem localPair_sum (N : ℕ) (g β : ℝ) (w : Landscape L) (P : Orb L) :
    (∑ x, localPair N g β w P x) = N*blockSum P (oneBody (N+1) g β w) := by
  simp only [localPair,blockSum_eq]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Site L))) (f := fun x j =>
    P _ j * triple N g β w _ x x j)]
  simp only [← mul_sum,triple_mid]
  simp only [mul_sum,mul_left_comm (N:ℝ)]

theorem triple_bound (N : ℕ) (g β : ℝ) (w : Landscape L) (x i j : Site L) :
    2*triple N g β w i x x j ≤ triple N g β w i x x i + triple N g β w j x x j := by
  have he := sand_nonneg g β w x (ann N i - ann N j)
  rw [transpose_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    map_sub,map_sub,map_sub,← meanOp_T _ _ _ ((ann N j)ᵀ * (hop N x x * ann N i)),
    transpose_mul,transpose_mul,transpose_transpose,hop_transpose,Matrix.mul_assoc] at he
  unfold triple
  linarith only [he]

theorem localPair_walk (N : ℕ) (g β : ℝ) (w : Landscape L) {t : ℝ} (ht : 0 ≤ t)
    (x : Site L) : localPair N g β w (walk L t) x ≤ N*occupationMean (N+1) g β w x := by
  have he := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (triple_bound N g β w x i j) (walk_nonneg ht i j)
  simp only [mul_add,sum_add_distrib] at he
  have hl : (∑ i, ∑ j, walk L t i j * triple N g β w i x x i) =
      N*occupationMean (N+1) g β w x := by
    simp only [← sum_mul,walk_row,one_mul,fun i => triple_diag N g β w x i,triple_mid]
    rfl
  have hr : (∑ i, ∑ j, walk L t i j * triple N g β w j x x j) =
      N*occupationMean (N+1) g β w x := by
    rw [sum_comm]
    simp only [← sum_mul,walk_col,one_mul,fun i => triple_diag N g β w x i,triple_mid]
    rfl
  rw [hl,hr] at he
  simp only [localPair, blockSum_eq]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [two_mul (↑N * occupationMean _ _ _ _ _)]
  simpa only [mul_sum,mul_left_comm (2:ℝ)] using he

theorem packet_value (p : Landscape L) (f : Site L → Site L → ℝ) :
    blockSum (packet p) f = ∑ x, p x * ∑ y, p y * f x y := by
  simp only [packet,blockSum_eq,Matrix.of_apply,mul_sum,mul_assoc]

theorem packet_trace (p : Landscape L) : (packet p).trace = weightSize p := by
  simp only [packet,weightSize,trace,diag_apply,of_apply,sq]

theorem packet_one (p : Landscape L) {g β M : ℝ} {w : Landscape L}
    (hp : ∀ x, 0 ≤ p x) (h : ∀ x, occupationMean N g β w x ≤ M) :
    blockSum (packet p) (oneBody N g β w) ≤ M * (∑ x, p x)^2 := by
  rw [packet_value]
  apply le_trans _ (le_of_eq (show (∑ x, p x * ∑ y, p y * M) = M * (∑ x, p x)^2 by
    simp only [← sum_mul]; ring))
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (oneBody_le h _ _) (hp y)) (hp x)

theorem packet_nonneg (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 ≤ β) (w p : Landscape L)
    (hp : ∀ x, 0 ≤ p x) : 0 ≤ blockSum (packet p) (oneBody N g β w) :=
  sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hp x) (hp y)) (oneBody_nonneg _ _ hb _ _ _)

theorem packet_field (w p : Landscape L) {d : ℝ} (h : ∀ x, w x ≤ d) :
    blockSum (packet p) (fun x y => oneSite w x y) ≤
      p ⬝ᵥ lap L *ᵥ p + d*weightSize p := by
  rw [packet_value, dotProduct,weightSize,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp_rw [mul_comm (p _) (oneSite _ _ _)]
  change p x * (oneSite w *ᵥ p) x ≤ _
  rw [oneSite_vec]
  linarith only [mul_le_mul_of_nonneg_right (h x) (sq_nonneg (p x))]

theorem lap_vanish (p : Landscape L) : ∑ x, (lap L *ᵥ p) x = 0 := by
  simp only [lap_vec,sum_sub_distrib,← mul_sum]
  rw [sum_comm]
  have he (v : Site L) : ∑ x, p (x+v) = ∑ x, p x :=
    Equiv.sum_comp (Equiv.addRight v) p
  simp only [sub_eq_add_neg,sum_add_distrib,he,sum_const,card_univ,nsmul_eq_mul,Axis,
    Fintype.card_fin,Nat.cast_ofNat]
  ring

theorem rate_one (N : ℕ) {g β : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ β)
    (w : Landscape L) (hw : ∀ z, 0 ≤ w z) (x y : Site L) :
    (lap L *ᵥ oneBody (N+1) g β w x) y ≤ bodyRate N g β w x y := by
  have h := mul_nonneg hg (triple_nn N g hb w x y y y)
  have hv := mul_nonneg (hw y) (oneBody_nonneg (N+1) g hb w x y)
  simp only [bodyRate,change_eq,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_sum,
    Matrix.mul_smul,map_sub,map_add,map_sum,map_smul,smul_eq_mul,cre_ann,
    lap_vec,oneBody,triple] at h hv ⊢
  linarith only [h,hv]

theorem packet_rate (N : ℕ) {g β M d : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ β) (w p : Landscape L)
    (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, 0 ≤ p x)
    (h : ∀ x, occupationMean (N+1) g β w x ≤ M) (hd : 0 ≤ d)
    (hl : ∀ x, (lap L *ᵥ p) x ≤ d * p x) :
    -(d * (M * (∑ x, p x)^2)) ≤ blockSum (packet p) (bodyRate N g β w) := by
  have he (x) : -(d * (M * ∑ y, p y)) ≤ ∑ y, p y * bodyRate N g β w x y := by
    apply le_trans _ (sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (rate_one N hg hb w hw x y) (hp y))
    change _ ≤ p ⬝ᵥ lap L *ᵥ (oneBody (N+1) g β w x)
    rw [dotProduct_mulVec,← mulVec_transpose,lap_symm,dotProduct]
    have hs := sum_nonneg (s := univ) fun y _ => mul_nonneg (sub_nonneg.mpr (hl y))
      (sub_nonneg.mpr (oneBody_le h x y))
    simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,lap_vanish,zero_mul] at hs
    have hu := sum_nonneg (s := univ) fun y _ => mul_nonneg (hp y)
      (oneBody_nonneg (N+1) g hb w x y)
    simp only [mul_assoc d,← mul_sum] at hs
    linarith only [hs,mul_nonneg hd hu]
  rw [packet_value]
  apply le_trans _ (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (he x) (hp x))
  rw [← sum_mul]
  exact le_of_eq (by ring)

end BH

end

/-!
## Local particle supply by a compactly supported reflection test
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def effort (p : Landscape L) (d : ℝ) (x : Site L) :=
  d*p x^2 + fgrad p x / 2

def price (p : Landscape L) (d u : ℝ) (x : Site L) :=
  4*u*p x^2 + effort p d x

theorem budget_particle {g d : ℝ} (hg : 0 ≤ g) (w p : Landscape L)
    (hw : ∀ x y, w y - w x ≤ d) (X : Labels L N) (i : Fin N) :
    (∑ a, particleBalance g w p a X i) ≤
      3*g*p (X i)^2*N + g * reservoir p X i - g * weightSize p * partners X i (X i) +
      (volume L * effort p d (X i) + ∑ x, effort p d x) := by
  have he (a) : particleBalance g w p a X i ≤
      3*g*p (X i)^2 * partners X i (a-X i) + g * (p (a-X i)^2 * partners X i (a-X i)) -
      g*p (a-X i)^2 * partners X i (X i) + (effort p d (X i) + effort p d (a-X i)) := by
    rw [particleBalance,onsite_flip,effort,effort]
    linarith only [mul_le_mul_of_nonneg_left (hw (X i) (a-X i))
      (add_nonneg (sq_nonneg (p (X i))) (sq_nonneg (p (a-X i)))),
      mul_nonneg (mul_nonneg hg (sq_nonneg (p (X i)))) (partners_nonneg X i (X i))]
  apply (sum_le_sum (s := univ) fun a _ => he a).trans
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  rw [translate_all _ (partners X i), translate_all _ (fun y => p y^2 * partners X i y),
    translate_all _ (fun y => p y^2),translate_all _ (effort p d)]
  exact add_le_add (sub_le_sub_right
    (add_le_add (mul_le_mul_of_nonneg_left (partners_total X i) (by positivity)) le_rfl) _) le_rfl

theorem budget_total {g d : ℝ} (hg : 0 ≤ g) (w p : Landscape L)
    (hw : ∀ x y, w y - w x ≤ d) (X : Labels L N) :
    (∑ a, ∑ i, particleBalance g w p a X i) ≤
      volume L * countW (price p d (g*rho L N)) (pack X) + N * (∑ x, effort p d x) -
      2*g*weightSize p*pairs (pack X) := by
  rw [sum_comm]
  apply (sum_le_sum fun i _ => budget_particle hg w p hw X i).trans
  simp only [count_labels,price,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,
    card_univ,nsmul_eq_mul,Fintype.card_fin,partners_sum]
  have hr := mul_le_mul_of_nonneg_left (reservoir_total p X) hg
  unfold weightedN at hr
  linarith only [hr,congrArg (fun t => 4*g*t*(∑ i, p (X i)^2)) (rho_volume L N)]

theorem budget_trace (N : ℕ) {g β d : ℝ} (hg : 0 ≤ g) (hβ : 0 < β)
    (w p : Landscape L) (hw : ∀ x y, w y - w x ≤ d) (hn : ∀ x, 0 ≤ p x) :
    2*g*weightSize p*testAvg g β w (@pairs L N) ≤
    volume L * testAvg (N := N) g β w (countW (price p d (g*rho L N))) + N*(∑ x, effort p d x) := by
  let u := countW (N := N) (price p d (g*rho L N))
  have h := sum_nonneg (s := univ) fun a _ => reflection_test N hg hβ w p hn a
  rw [sum_comm] at h
  have hi : 0 ≤ ∑ m : Fock L N, ∑ X,
      (volume L * u (pack X) + N*(∑ x, effort p d x) - 2*g*weightSize p*pairs (pack X)) *
      (halfCol g β w m X)^2 := by
    apply h.trans
    refine sum_le_sum fun m _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun X _ => ?_
    simp only [← sum_mul]
    exact mul_le_mul_of_nonneg_right (budget_total hg w p hw X) (sq_nonneg _)
  have hh := halfCol_mass N g β w
  have hu := testAvg_eq g β w u
  have hv := testAvg_eq g β w (@pairs L N)
  simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,mul_assoc,← mul_sum] at hi
  unfold mass at hh
  rw [← hu,← hv,hh] at hi
  apply le_of_mul_le_mul_left _ (total_pos (ext_symm N g w) β)
  change _ ≤ _ * (volume L * testAvg g β w u + _)
  linarith only [hi]

theorem price_le (N : ℕ) (g β : ℝ) (w p q : Landscape L)
    {d u b : ℝ} (hb : 0 ≤ β) (hq : ∀ x, price p d u x ≤ b*q x) :
    testAvg (N := N) g β w (countW (price p d u)) ≤ b*testAvg (N := N) g β w (countW q) := by
  rw [field_linear,field_linear,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hq x) (occupationMean_pos _ _ hb _ _)

variable {g h β : ℝ}

theorem Scale.local_budget (s : Scale L N g h) (hl : h ≤ L+3)
    (hb : h^2 ≤ β) (p q w : Landscape L) (hp : ∀ x, 0 ≤ p x)
    (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, w x ≤ g*rho L N / 100000)
    (hf : ∑ x, fgrad p x ≤ 3/2*(g*rho L N)*weightSize p)
    (hq : ∀ x, price p (g*rho L N/100000) (g*rho L N) x ≤ 5*(g*rho L N)*q x) :
    rho L N * weightSize p / 21 ≤ testAvg (N := N) g β w (countW q) := by
  have hu := mul_pos s.coupling s.ρ
  have ht := (pow_pos s.pos 2).trans_le hb
  have hh := budget_trace N s.coupling.le ht w p
    (fun x y => (sub_le_self _ (hw x)).trans (hw' y)) hp
  have hv := volume_pos L
  have hd := mul_le_mul_of_nonneg_left (price_le N g β w p q ht.le hq) hv.le
  have hs : 0 ≤ weightSize p := sum_nonneg fun _ _ => sq_nonneg _
  have hc := mul_le_mul_of_nonneg_left (s.positive_contact hl hb w hw
    (fun x => by linarith only [hw' x,hu])) hs
  have he : (∑ x, effort p (g*rho L N / 100000) x) ≤ 751/1000 * (g*rho L N) * weightSize p := by
    simp only [effort,sum_add_distrib,← mul_sum,← sum_div]
    unfold weightSize at *
    linarith only [hf,mul_nonneg hu.le hs]
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hv (show (0:ℝ) < 5 by norm_num)) hu)
  linarith only [hh,hd,hc,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) N),
    mul_nonneg (mul_nonneg hu.le hs) (Nat.cast_nonneg (α := ℝ) N),
    congrArg (fun t => 5*(g*rho L N)*t*weightSize p/21) (rho_volume L N)]

theorem count_scale (N : ℕ) (g β : ℝ) (w q : Landscape L) (d : ℝ) :
    testAvg (N := N) g β w (countW (fun x => d*q x)) =
    d * testAvg (N := N) g β w (countW q) := by
  rw [field_linear,field_linear,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem Scale.profile_raise (s : Scale L N g h) (hl : h ≤ L+3)
    (hb : h^2 ≤ β) (p q : Landscape L) (hp : ∀ x, 0 ≤ p x)
    (hn : ∀ x, 0 ≤ q x) (hm : ∀ x, q x ≤ 1)
    (hf : ∑ x, fgrad p x ≤ 3/2*(g*rho L N)*weightSize p)
    (hq : ∀ x, price p (g*rho L N/100000) (g*rho L N) x ≤ 5*(g*rho L N)*q x) :
    let d := g*rho L N/100000
    d*(rho L N * weightSize p / 21) ≤
      pot (extH N g (fun x => d*q x)) β - pot (extH N g (0 : Landscape L)) β := by
  intro d
  let w := fun x => d*q x
  have hd : 0 ≤ d := div_nonneg (mul_pos s.coupling s.ρ).le (by norm_num)
  have hh := s.local_budget hl hb p q w hp (fun x => mul_nonneg hd (hn x))
    (fun x => mul_le_of_le_one_right hd (hm x)) hf hq
  have he := pot_comparison (ext_symm N g w) (ext_symm N g 0) ((pow_pos s.pos 2).trans_le hb)
  rw [show extH N g 0 - extH N g w = -(diagonal (countW w)) by
    rw [ext_field N g w,sub_add_cancel_left],mul_neg,trace_neg,← testAvg] at he
  have ht : testAvg (N := N) g β w (countW w) = d * testAvg (N := N) g β w (countW q) :=
    count_scale N g β w q d
  rw [ht] at he
  change _ ≤ pot (extH N g w) β - _
  linarith only [he,mul_le_mul_of_nonneg_left hh hd]

end BH

end

/-!
## Dirichlet cost of an exponential test in the occupation basis
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem tier_nonneg (x y : Labels L N) : 0 ≤ tier N (neighbors L) x y := by
  rw [tier,Matrix.sum_apply]
  refine sum_nonneg fun i _ => ?_
  rw [slot_entry]
  split
  · exact neighbors_nonneg _ _
  exact le_rfl

theorem tier_sym (x y : Labels L N) :
    tier N (neighbors L) x y = tier N (neighbors L) y x := by
  have he : (neighbors L)ᵀ = neighbors L := by
    ext u v
    rw [transpose_apply,neighbors_symm]
  rw [← transpose_apply (tier N (neighbors L)) x y,tier_transpose,he]

theorem mult_acts (v : Fock L N → ℝ) : Acts (diagonal (fun X => v (pack X))) (diagonal v) := by
  rw [acts_iff]
  intro f
  funext X
  rw [B_diag,mulVec_diagonal]

def driftTest (g : ℝ) (w : Landscape L) (v : Field L N) :=
  diagonal v * ad (externalRaw N g w) (diagonal v)

theorem driftTest_sym (g : ℝ) (w : Landscape L) (v : Field L N) (X Y : Labels L N) :
    driftTest g w v X Y + driftTest g w v Y X =
      tier N (neighbors L) X Y * (v X - v Y)^2 := by
  simp only [driftTest,ad,diagonal_mul,Matrix.sub_apply,mul_diagonal,
    externalRaw,diagonal_apply]
  by_cases h : X = Y
  · rw [h]
    ring
  rw [tier_sym Y]
  simp only [h, Ne.symm h, ite_false]
  ring

theorem driftTest_bound (g : ℝ) (w : Landscape L) (v f : Field L N) :
    2 * (f ⬝ᵥ driftTest g w v *ᵥ f) ≤
      ∑ X, (∑ i, ∑ y, neighbors L (X i) y * (v X - v (Function.update X i y))^2) * f X ^ 2 := by
  have hn (X Y : Labels L N) : 0 ≤ driftTest g w v X Y + driftTest g w v Y X := by
    rw [driftTest_sym]
    exact mul_nonneg (tier_nonneg _ _) (sq_nonneg _)
  apply (sym_row_bound _ f hn).trans
  simp only [driftTest_sym]
  refine le_of_eq (sum_congr rfl fun X _ => congrArg (· * f X ^ 2) ?_)
  exact tier_vec (neighbors L) (fun Y => (v X - v Y)^2) X

theorem drift_average (g β : ℝ) (w : Landscape L) (v D : Fock L N → ℝ)
    (h : ∀ X : Labels L N,
      (∑ i, ∑ y, neighbors L (X i) y * (v (pack X) - v (pack (Function.update X i y)))^2) ≤
      2 * D (pack X)) :
    (Gibbs (extH N g w) β * (diagonal v * ad (extH N g w) (diagonal v))).trace ≤
      testAvg g β w D := by
  have he := ((mult_acts v).product ((external_acts N g w).comm (mult_acts v))).half g β w
  rw [Gibbs,Matrix.smul_mul,trace_smul,smul_eq_mul,← he,testAvg, Gibbs,Matrix.smul_mul,
    trace_smul,smul_eq_mul,← diagonal_half]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (total_pos (ext_symm _ _ _) _).le)
  refine sum_le_sum fun m _ => ?_
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  apply (driftTest_bound g w (fun X => v (pack X)) (halfCol g β w m)).trans
  rw [mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h X) (sq_nonneg _)

theorem exp_square {x : ℝ} (h : x ≤ 1/2) : (1-Real.exp x)^2 ≤ 4*x^2 := by
  have hl := Real.add_one_le_exp x
  rcases le_total x 0 with hx|hx
  · have hu : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
    nlinarith
  have he := (le_div_iff₀ (by linarith : 0 < 1-x)).mp
    (Real.exp_bound_div_one_sub_of_interval hx (by linarith))
  have hu : Real.exp x ≤ 2 := by nlinarith [Real.exp_pos x]
  nlinarith [mul_le_mul_of_nonneg_right hu hx]

theorem count_change (w : Landscape L) (X : Labels L N) (i : Fin N) (y : Site L) :
    countW w (pack (Function.update X i y)) = countW w (pack X) + (w y-w (X i)) := by
  rw [count_labels,count_labels,← sub_eq_iff_eq_add',← sum_sub_distrib,Fintype.sum_eq_single i]
  · rw [Function.update_self]
  intro k hk
  rw [Function.update_of_ne hk,sub_self]

def census (p : Landscape L) := countW (N := N) (fun x => p x ^ 2)

theorem census_nonneg (p : Landscape L) (m : Fock L N) : 0 ≤ census p m :=
  countW_nonneg (fun _ => sq_nonneg _) m

def damp (p : Landscape L) (r : ℝ) (m : Fock L N) := Real.exp (-r * census p m)

theorem damp_step (p : Landscape L) (hn : ∀ x, 0 ≤ p x) (hp : ∀ x, p x ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (X : Labels L N) (i : Fin N) (y : Site L) :
    (damp p r (pack X) - damp p r (pack (Function.update X i y)))^2 ≤
      damp p r (pack X)^2 * (16*r^2 * (p (X i)-p y)^2) := by
  let d := -r * (p y ^ 2 - p (X i)^2)
  have hd : d ≤ 1/2 := by
    have ht : p (X i)^2 ≤ 1 := by nlinarith [hn (X i),hp (X i)]
    unfold d
    nlinarith [mul_nonneg hr (sq_nonneg (p y))]
  have he : damp p r (pack (Function.update X i y)) = damp p r (pack X)*Real.exp d := by
    rw [damp,damp,census,count_change,mul_add,Real.exp_add]
  rw [he, ← mul_one_sub, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (exp_square hd).trans
  have ha : (p (X i)+p y)^2 ≤ 4 := by nlinarith [hn (X i), hn y,hp (X i),hp y]
  unfold d
  linarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg (sq_nonneg r) (sq_nonneg (p (X i)-p y)))]

theorem damp_cost (p : Landscape L) (hn : ∀ x, 0 ≤ p x) (hm : ∀ x, p x ≤ 1)
    {u r : ℝ} (hu : 0 ≤ u) (hp : ∀ x, fgrad p x ≤ 2*(3/4*u)*p x^2)
    (hr : 0 ≤ r) (hr' : r ≤ 1/400) (X : Labels L N) :
    (∑ i, ∑ y, neighbors L (X i) y * (damp p r (pack X) -
      damp p r (pack (Function.update X i y)))^2) ≤
    2 * (damp p r (pack X)^2 * (u / 10000 * census p (pack X))) := by
  have hx : (∑ i, fgrad p (X i)) ≤ 2*(3/4*u)*census p (pack X) := by
    rw [census,count_labels,mul_sum]
    exact sum_le_sum fun i _ => hp (X i)
  have h₁ : (∑ i, ∑ y, neighbors L (X i) y * (damp p r (pack X) -
      damp p r (pack (Function.update X i y)))^2) ≤
      damp p r (pack X)^2 * (16*r^2 * ∑ i, fgrad p (X i)) := by
    simp only [fgrad,mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun y _ => ?_
    apply (mul_le_mul_of_nonneg_left (damp_step p hn hm hr (by linarith) X i y)
      (neighbors_nonneg _ _)).trans
    exact le_of_eq (by ring)
  apply h₁.trans
  rw [mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 16*r^2)).trans
  have hh := mul_nonneg hu (census_nonneg p (pack X))
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hr' 2) hh,hh]

end BH

end

/-!
## Exponential lower-tail bound by variational comparison in the same N sector
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem weighted_change (N : ℕ) (g : ℝ) {β : ℝ} (hβ : 0 < β) (w : Landscape L)
    (v : Fock L N → ℝ) (μ : ℝ) :
    let A := extH N g (0 : Landscape L)
    let D := extH N g w
    let C := diagonal v
    (1+β*μ) * testAvg g β (0 : Landscape L) (fun m => v m ^ 2) ≤
      β * ((Gibbs A β * (C * ad A C)).trace +
        testAvg g β (0 : Landscape L) (fun m => v m ^ 2 * countW w m)) +
      Real.exp (β * (μ + pot A β - pot D β)) * testAvg g β w (fun m => v m ^ 2) := by
  intro A D C
  have hh := Gibbs_change (ext_symm N g 0) (ext_symm N g w) C hβ μ
  have hc : Cᵀ = C := diagonal_transpose _
  have he : C*C = diagonal (fun m => v m ^ 2) := by simp only [C,diagonal_mul_diagonal,sq]
  have hd : C * (D * C - C * A) = C * ad A C +
      diagonal (fun m => v m ^ 2 * countW w m) := by
    have hw : D = A + diagonal (countW w) := ext_field _ _ _
    rw [hw,add_mul,add_sub_right_comm,mul_add, ad]
    rw [show C = diagonal v from rfl, diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 2
    funext m
    ring
  rw [hc,he,hd,mul_add,trace_add] at hh
  exact hh

theorem testAvg_le (g : ℝ) {β : ℝ} (hβ : 0 ≤ β) (w : Landscape L)
    (v : Fock L N → ℝ) {c : ℝ} (hc : ∀ m, v m ≤ c) : testAvg g β w v ≤ c := by
  rw [testAvg_diag]
  apply (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hc m) (Gibbs_pos_diag g hβ w m)).trans
  rw [← sum_mul]
  change (Gibbs (extH N g w) β).trace * c ≤ _
  rw [Gibbs_trace (ext_symm _ _ _),one_mul]

def damped (N : ℕ) (g β : ℝ) (p : Landscape L) (r : ℝ) :=
  testAvg g β (0 : Landscape L) (N := N) (fun m => damp p r m ^ 2)

def dampedCount (N : ℕ) (g β : ℝ) (p : Landscape L) (r : ℝ) :=
  testAvg g β (0 : Landscape L) (N := N) (fun m => damp p r m ^ 2 * census p m)

theorem damped_deriv (N : ℕ) (g β : ℝ) (p : Landscape L) (r : ℝ) :
    HasDerivAt (damped N g β p) (-2*dampedCount N g β p r) r := by
  unfold damped dampedCount
  simp only [testAvg_diag,mul_sum]
  apply HasDerivAt.fun_sum
  intro m _
  unfold damp
  have h := (((hasDerivAt_id' r).neg.mul_const (census p m)).exp.pow 2).const_mul
    (Gibbs (extH N g (0 : Landscape L)) β m m)
  convert h using 1
  simp only [Pi.neg_apply]
  ring

variable {g h : ℝ}

theorem Scale.damped_estimate (s : Scale L N g h) (hl : h ≤ L+3)
    {β : ℝ} (hβ : h^2 ≤ β) (p : Landscape L)
    (hp : ∀ x, fgrad p x ≤ 2*(3/4*(g*rho L N))*p x^2)
    (hn : ∀ x, 0 ≤ p x) (hm : ∀ x, p x ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/400) :
    let u := g*rho L N / 10000
    let c := rho L N * weightSize p / 40
    (1+β*(u*c)) * damped N g β p r ≤
      β * (2*u*dampedCount N g β p r) + Real.exp (-β*(u*c)) := by
  intro u c
  let w := fun x => u * p x^2
  let A := extH N g (0 : Landscape L)
  let D := extH N g w
  have hb := (pow_pos s.pos 2).trans_le hβ
  have hu := mul_pos s.coupling s.ρ
  have ht : u * (rho L N * weightSize p / 20) ≤ pot D β - pot A β :=
    s.raise hl hβ p hp hn hm
  have hx : β * (u*c + pot A β - pot D β) ≤ -β*(u*c) := by
    unfold c
    linarith only [mul_le_mul_of_nonneg_left ht hb.le]
  have hw (m : Fock L N) : countW w m = u * census p m := by
    simp only [census,countW,w,mul_sum,mul_assoc]
  have hc : testAvg (N := N) g β w (fun m => damp p r m ^ 2) ≤ 1 := by
    apply testAvg_le g hb.le
    intro m
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (census_nonneg _ _)))
  have hs : testAvg (N := N) g β 0 (fun m => damp p r m ^ 2 * (u * census p m)) =
      u*dampedCount N g β p r := by
    rw [dampedCount,testAvg_diag,testAvg_diag,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  apply (weighted_change N g hb w (damp p r) (u*c)).trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hb.le
    have hd := drift_average g β 0 (damp p r) (fun m : Fock L N => damp p r m^2 * (u * census p m))
      (damp_cost p hn hm hu.le hp hr hr' (N := N))
    simp_rw [hw,hs]
    change _ ≤ testAvg (N := N) g β 0 (fun m => damp p r m ^ 2 * (u*census p m)) at hd
    rw [hs] at hd
    linarith only [hd]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le hc).trans (Real.exp_le_exp.mpr hx)

theorem decay_compare (f d : ℝ → ℝ) (h : ∀ r, HasDerivAt f (d r) r)
    (hf : f 0 ≤ 1) {b c a : ℝ} (ha : 0 ≤ a) (hac : a ≤ b) (hc : 0 ≤ c)
    (ht : ∀ r ∈ Set.Icc 0 a, (1+b*c)*f r ≤ -b*d r + Real.exp (-(b*c))) :
    f a ≤ Real.exp (-(a*c)) := by
  let u := fun r => f r * Real.exp (r*c)
  have hd (r) : HasDerivAt u (d r * Real.exp (r*c) + f r * (Real.exp (r*c) * c)) r := by
    simpa only [one_mul] using! (h r).mul (((hasDerivAt_id' r).mul_const c).exp)
  have hcon : ContinuousOn u (Set.Icc 0 a) := fun r _ => (hd r).continuousAt.continuousWithinAt
  obtain ⟨t,ht',hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ha) hcon
  rw [isMaxOn_iff] at hm
  suffices hu : u t ≤ 1 by
    have hh := (hm a (Set.right_mem_Icc.mpr ha)).trans hu
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    exact hh
  rcases ht'.1.eq_or_lt with h0|h0
  · rw [← h0]
    simpa [u] using hf
  have he := min_left (f := -u) h0 (fun r hr =>
    neg_le_neg (hm r ⟨hr.1,hr.2.trans ht'.2⟩)) (hd t).neg
  have hp : 0 ≤ d t + f t * c := by
    apply nonneg_of_mul_nonneg_right _ (Real.exp_pos (t*c))
    linarith only [he]
  have hg : f t ≤ Real.exp (-(t*c)) := by
    apply le_trans _ (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (ht'.2.trans hac) hc)))
    linarith only [ht t ht',mul_nonneg (ha.trans hac) hp]
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at hg
  exact hg

theorem damped_zero (N : ℕ) (g β : ℝ) (p : Landscape L) : damped N g β p 0 = 1 := by
  simp only [damped,testAvg_diag,damp,neg_zero,zero_mul,Real.exp_zero,one_pow,mul_one]
  exact Gibbs_trace (ext_symm _ _ _) _

theorem Scale.damped (s : Scale L N g h) (hl : h ≤ L+3)
    {β : ℝ} (hβ : 2^18*h^2 ≤ β) (p : Landscape L)
    (hp : ∀ x, fgrad p x ≤ 2*(3/4*(g*rho L N))*p x^2)
    (hn : ∀ x, 0 ≤ p x) (hm : ∀ x, p x ≤ 1) :
    damped N g β p (1/400) ≤ Real.exp (-(1/400*(rho L N * weightSize p / 40))) := by
  let u := g*rho L N / 10000
  let c := rho L N * weightSize p / 40
  have hc : 0 ≤ c :=
    div_nonneg (mul_nonneg s.ρ.le (sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num)
  have hb : (1:ℝ)/400 ≤ β*u := by
    unfold u
    linarith only [mul_le_mul_of_nonneg_right hβ (mul_pos s.coupling s.ρ).le,s.identity]
  apply decay_compare (BH.damped N g β p) (fun r => -2*dampedCount N g β p r)
    (damped_deriv N g β p) (damped_zero N g β p).le (by norm_num) hb hc
  intro r hr
  have he := s.damped_estimate hl (show h^2 ≤ β by linarith [sq_nonneg h]) p hp hn hm hr.1 hr.2
  change (1+β*(u*c)) * _ ≤ β * (2*u*_) + Real.exp (-β*(u*c)) at he
  rw [neg_mul, ← mul_assoc β u] at he
  rw [neg_mul]
  linarith only [he]

def canonicalProb (g T : ℝ) (E : Fock L N → Prop) :=
  ∑ m, if E m then state L N g T m m else 0

/-- Simultaneous lower tail for a nonnegative smooth profile. -/
theorem Scale.shortage (s : Scale L N g h) (hl : h ≤ L+3)
    {β : ℝ} (hβ : 2^18*h^2 ≤ β) (p : Landscape L)
    (hp : ∀ x, fgrad p x ≤ 2*(3/4*(g*rho L N))*p x^2)
    (hn : ∀ x, 0 ≤ p x) (hm : ∀ x, p x ≤ 1) :
    canonicalProb (L := L) (N := N) g β⁻¹
      (fun m => census p m ≤ rho L N * weightSize p / 160) ≤
      Real.exp (-(rho L N * weightSize p / 32000)) := by
  have hb : 0 < β := by have := pow_pos s.pos 2; linarith
  let c := rho L N * weightSize p / 32000
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-c))
  rw [← Real.exp_add]
  have he := s.damped hl hβ p hp hn hm
  rw [show -(rho L N * weightSize p / 32000) + -c =
      -(1/400 * (rho L N * weightSize p / 40)) by unfold c; ring]
  apply le_trans _ he
  rw [BH.damped,testAvg_diag,canonicalProb,sum_mul]
  simp only [← ext_state L N g hb]
  refine sum_le_sum fun m _ => ?_
  have hm' := Gibbs_pos_diag g hb.le (0 : Landscape L) m
  split
  · rename_i ht
    apply mul_le_mul_of_nonneg_left _ hm'
    rw [damp,sq,← Real.exp_add, Real.exp_le_exp]
    unfold c
    linarith only [ht]
  rw [zero_mul]
  exact mul_nonneg hm' (sq_nonneg _)

end BH

end

/-!
## Upper deviations by a bounded exponential test at fixed particle number
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def stopped (p : Landscape L) (K r : ℝ) (m : Fock L N) :=
  Real.exp (r * min (countW p m) K)

def stoppedMean (N : ℕ) (g β : ℝ) (p : Landscape L) (K r : ℝ) :=
  testAvg g β (0 : Landscape L) (N := N) (fun m => stopped p K r m ^ 2)

def stoppedSlope (N : ℕ) (g β : ℝ) (p : Landscape L) (K r : ℝ) :=
  testAvg g β (0 : Landscape L) (N := N) (fun m => stopped p K r m ^ 2 * min (countW p m) K)

theorem stopped_deriv (N : ℕ) (g β : ℝ) (p : Landscape L) (K r : ℝ) :
    HasDerivAt (stoppedMean N g β p K) (2 * stoppedSlope N g β p K r) r := by
  unfold stoppedMean stoppedSlope
  simp only [testAvg_diag,stopped,mul_sum]
  apply HasDerivAt.fun_sum
  intro m _
  have hd := (((hasDerivAt_id' r).mul_const (min (countW p m) K)).exp.pow 2).const_mul
    (Gibbs (extH N g (0 : Landscape L)) β m m)
  convert hd using 1
  ring

theorem stopped_init (N : ℕ) (g β : ℝ) (p : Landscape L) (K : ℝ) :
    stoppedMean N g β p K 0 = 1 := by
  simp only [stoppedMean,testAvg_diag,stopped,zero_mul,Real.exp_zero,one_pow,mul_one]
  exact Gibbs_trace (ext_symm _ _ _) _

theorem stopped_step {a r : ℝ} (hr : 0 ≤ r) (hra : r ≤ a)
    (p : Landscape L) (K : ℝ) (hp : ∀ x y, a * |p y - p x| ≤ 1/2)
    (X : Labels L N) (i : Fin N) (y : Site L) :
    (stopped p K r (pack X) - stopped p K r (pack (Function.update X i y)))^2 ≤
      stopped p K r (pack X)^2 * (4*a^2*(p (X i)-p y)^2) := by
  let d := min (countW p (pack (Function.update X i y))) K - min (countW p (pack X)) K
  have hd : |d| ≤ |p y - p (X i)| := by
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    rw [count_change,add_sub_cancel_left,sub_self,abs_zero,max_eq_left (abs_nonneg _)]
  have he : |r*d| ≤ a * |p y - p (X i)| := by
    rw [abs_mul,abs_of_nonneg hr]
    exact mul_le_mul hra hd (abs_nonneg _) (hr.trans hra)
  have hu : stopped p K r (pack (Function.update X i y)) = stopped p K r (pack X) * Real.exp (r*d) := by
    rw [stopped,stopped,← Real.exp_add,← mul_add]
    unfold d
    rw [add_sub_cancel]
  rw [hu,← mul_one_sub,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (exp_square ((le_abs_self _).trans (he.trans (hp _ _)))).trans
  have hm := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow a,sq_abs,sub_sq_comm] at hm
  linarith only [hm]

theorem stopped_cost {a r d : ℝ} (hr : 0 ≤ r) (hra : r ≤ a) (hd : 0 ≤ d)
    (p : Landscape L) (K : ℝ) (hp : ∀ x y, a * |p y - p x| ≤ 1/2)
    (w : Landscape L) (hw : ∀ x, 2*a^2 * fgrad p x + w x ≤ -d * p x)
    (X : Labels L N) :
    (∑ i, ∑ y, neighbors L (X i) y * (stopped p K r (pack X) -
        stopped p K r (pack (Function.update X i y)))^2) ≤
    2 * (stopped p K r (pack X)^2 * (-d * min (countW p (pack X)) K - countW w (pack X))) := by
  have hh : (∑ i, ∑ y, neighbors L (X i) y * (stopped p K r (pack X) -
        stopped p K r (pack (Function.update X i y)))^2) ≤
      stopped p K r (pack X)^2 * (4*a^2* ∑ i, fgrad p (X i)) := by
    simp only [fgrad,mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun y _ => ?_
    apply (mul_le_mul_of_nonneg_left (stopped_step hr hra p K hp X i y)
      (neighbors_nonneg _ _)).trans
    exact le_of_eq (by ring)
  apply hh.trans
  rw [mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hs := sum_le_sum (s := univ) fun i _ => hw (X i)
  simp only [sum_add_distrib,← mul_sum,← count_labels] at hs
  rw [count_labels (fgrad p)] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left (min_le_left (countW p (pack X)) K) hd]

theorem stopped_exp (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 < β)
    {a r d : ℝ} (hr : 0 ≤ r) (hra : r ≤ a) (hd : 0 ≤ d)
    (p : Landscape L) {K : ℝ} (hk : 0 ≤ K) (hp : ∀ x y, a * |p y - p x| ≤ 1/2)
    (w : Landscape L) (hw : ∀ x, 2*a^2 * fgrad p x + w x ≤ -d * p x)
    (C E : ℝ) (hC : β * (-d*C + pot (extH N g (0 : Landscape L)) β - pot (extH N g w) β) +
        2*a*K ≤ E) :
    (1 - β*d*C)*stoppedMean N g β p K r + β*d*stoppedSlope N g β p K r ≤ Real.exp E := by
  let v := stopped p K r (L := L) (N := N)
  let A := extH N g (0 : Landscape L)
  let P := testAvg g β (0 : Landscape L) (fun m => v m ^ 2 * countW w m)
  have hh := weighted_change N g hb w v (-d*C)
  have ht := drift_average g β 0 v (fun m => v m ^ 2 * (-d * min (countW p m) K - countW w m))
    (stopped_cost hr hra hd p K hp w hw)
  have he : testAvg g β (0 : Landscape L)
      (fun m => v m ^ 2 * (-d * min (countW p m) K - countW w m)) =
      -d * stoppedSlope N g β p K r - P := by
    simp only [stoppedSlope,P,v,testAvg_diag,mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he] at ht
  have hu : Real.exp (β * (-d*C + pot A β - pot (extH N g w) β)) *
      testAvg g β w (fun m => v m ^ 2) ≤ Real.exp E := by
    have hv : testAvg g β w (fun m => v m ^ 2) ≤ Real.exp (2*a*K) := by
      apply testAvg_le g hb.le
      intro m
      rw [show v m = Real.exp _ by rfl,sq,← Real.exp_add,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left (min_le_right (countW p m) K) hr,
        mul_le_mul_of_nonneg_right hra hk]
    apply (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    exact hC
  unfold stoppedMean
  unfold P A v at *
  linarith only [hh,hu,mul_le_mul_of_nonneg_left ht hb.le]

theorem growth_compare (f d : ℝ → ℝ) (h : ∀ r, HasDerivAt f (d r) r)
    (hf : f 0 ≤ 1) {b c a : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : ∀ r ∈ Set.Icc 0 a, (1-b*c)*f r + b*d r ≤ 1) :
    f a ≤ Real.exp (a*c) := by
  let u := fun r => f r * Real.exp (-(r*c))
  have hd (r) : HasDerivAt u (d r * Real.exp (-(r*c)) + f r * (Real.exp (-(r*c)) * (-c))) r := by
    simpa only [one_mul] using! (h r).mul (((hasDerivAt_id' r).mul_const c).neg.exp)
  have hcon : ContinuousOn u (Set.Icc 0 a) := fun r _ => (hd r).continuousAt.continuousWithinAt
  obtain ⟨t,ht',hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ha) hcon
  rw [isMaxOn_iff] at hm
  suffices hu : u t ≤ 1 by
    have hh := (hm a (Set.right_mem_Icc.mpr ha)).trans hu
    unfold u at hh
    rw [Real.exp_neg, ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul] at hh
    exact hh
  rcases ht'.1.eq_or_lt with h0|h0
  · rw [← h0]
    simpa [u] using hf
  have he := min_left (f := -u) h0 (fun r hr =>
    neg_le_neg (hm r ⟨hr.1,hr.2.trans ht'.2⟩)) (hd t).neg
  have hp : 0 ≤ d t - f t * c := by
    apply nonneg_of_mul_nonneg_right _ (Real.exp_pos (-(t*c)))
    linarith only [he]
  have hg : f t ≤ 1 := by linarith only [ht t ht',mul_nonneg hb hp]
  unfold u
  exact (mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le).trans
    (by rw [one_mul]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht'.1 hc)))

theorem stopped_probability (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 < β) (p : Landscape L)
    (a K : ℝ) : Real.exp (2*a*K) * canonicalProb (N := N) g β⁻¹ (fun m => K ≤ countW p m) ≤
      stoppedMean N g β p K a := by
  rw [stoppedMean,testAvg_diag,ext_state L N g hb,canonicalProb,mul_sum]
  refine sum_le_sum fun m _ => ?_
  have hp := Gibbs_pos_diag g hb.le (0 : Landscape L) m
  rw [ext_state L N g hb] at hp
  split_ifs with h
  · rw [stopped,min_eq_right h,sq,← Real.exp_add, show 2*a*K = a*K+a*K by ring,mul_comm]
  rw [mul_zero]
  exact mul_nonneg hp (sq_nonneg _)

theorem upper_deviation (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 < β)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (p : Landscape L) {K : ℝ} (hk : 0 ≤ K) (hp : ∀ x y, a * |p y - p x| ≤ 1/2)
    (w : Landscape L) (hw : ∀ x, 2*a^2 * fgrad p x + w x ≤ -d * p x)
    {C : ℝ} (hc : 0 ≤ C) (hC : β * (-d*C + pot (extH N g (0 : Landscape L)) β -
        pot (extH N g w) β) + 2*a*K ≤ 0) :
    canonicalProb (N := N) g β⁻¹ (fun m => K ≤ countW p m) ≤ Real.exp (-2*a*(K-C)) := by
  have hg := growth_compare (stoppedMean N g β p K) _ (stopped_deriv N g β p K)
    (stopped_init N g β p K).le ha (show 0 ≤ β*d/2 by positivity)
    (show 0 ≤ 2*C by positivity) (by
      intro r hr
      have hh := stopped_exp N g hb hr.1 hr.2 hd p hk hp w hw C 0 hC
      rw [Real.exp_zero] at hh
      linarith only [hh])
  apply le_of_mul_le_mul_left _ (Real.exp_pos (2*a*K))
  rw [← Real.exp_add,show 2*a*K + -2*a*(K-C) = a*(2*C) by ring]
  exact (stopped_probability N g hb p a K).trans hg

end BH

end

/-!
## A simultaneous upper tail for the local particle number
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem fgrad_pos (p : Landscape L) (x : Site L) : 0 ≤ fgrad p x :=
  sum_nonneg fun y _ => mul_nonneg (neighbors_nonneg x y) (sq_nonneg _)

variable {g h β a K : ℝ}

/-- A simultaneous upper tail. The test can cover many disjoint regions.
Neither a product Gibbs law nor a bound on site occupations is assumed. -/
theorem Scale.overload (s : Scale L N g h) (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    (p : Landscape L) (hn : ∀ x, 0 ≤ p x) (hm : ∀ x, p x ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1/10000) (hk : 0 ≤ K)
    (hd : ∀ x, 2*a^2 * fgrad p x ≤ g*rho L N / 200000)
    (he : 2*a^2 * ∑ x, fgrad p x ≤ g*rho L N / 200000 / 200 * ∑ x, p x) :
    canonicalProb (N := N) g β⁻¹ (fun m => K ≤ countW p m) ≤
      Real.exp (-2*a*(K - (1016/1000*rho L N*(∑ x, p x) + 2*a*K))) := by
  let d := g*rho L N / 200000
  let v := fun x => d*p x + 2*a^2 * fgrad p x
  have hh := s.pos
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  have hu := mul_pos s.coupling s.ρ
  have hz : 0 ≤ d := div_nonneg hu.le (by norm_num)
  have hx : 1 ≤ β*d := by
    unfold d
    linarith only [mul_le_mul_of_nonneg_right hb hu.le,s.identity]
  have hv (x) : 0 ≤ v x := add_nonneg (mul_nonneg hz (hn x))
    (mul_nonneg (by positivity) (fgrad_pos p x))
  have hw (x) : |(-v) x| ≤ g*rho L N/100000 := by
    rw [Pi.neg_apply,abs_neg,abs_of_nonneg (hv x)]
    have hh' := mul_le_of_le_one_right hz (hm x)
    unfold v
    unfold d at *
    linarith only [hh',hd x]
  have hs : 0 ≤ ∑ x, p x := sum_nonneg fun _ _ => hn _
  have hρ := s.ρ
  refine upper_deviation N g hp ha hz p hk ?_ (-v) ?_ (by positivity) ?_
  · intro x y
    have he : |p y - p x| ≤ 1 := abs_le.mpr
      ⟨by linarith only [hn y,hm x],by linarith only [hn x,hm y]⟩
    linarith only [mul_le_of_le_one_right ha he,ha']
  · intro x
    rw [Pi.neg_apply]
    unfold v
    exact le_of_eq (by ring)
  have hf := s.field_gap hl hb (-v) hw v hv
  rw [neg_add_cancel] at hf
  have hv' : ∑ x, v x ≤ 1005/1000*d*∑ x, p x := by
    simp only [v,sum_add_distrib,← mul_sum,d]
    linarith only [he]
  have hc : pot (extH N g (0 : Landscape L)) β - pot (extH N g (-v)) β ≤
      d * (1016/1000 * rho L N * ∑ x, p x) := by
    linarith only [hf,mul_le_mul_of_nonneg_left hv' hρ.le,
      mul_nonneg (mul_nonneg hz hρ.le) hs]
  linarith only [mul_le_mul_of_nonneg_left hc hp.le,
    mul_le_mul_of_nonneg_right hx (mul_nonneg ha hk)]

theorem overload_rate {a K m : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/10000)
    (hm : 0 ≤ m) (hk : 11/10*m ≤ K) :
    Real.exp (-2*a*(K-(1016/1000*m + 2*a*K))) ≤ Real.exp (-(a*K/8)) := by
  apply Real.exp_le_exp.mpr
  have ht : 0 ≤ K := by linarith only [hm,hk]
  have hh : K/8 ≤ 2*(K-(1016/1000*m + 2*a*K)) := by
    linarith only [ht,hk,mul_le_mul_of_nonneg_right ha' ht]
  linarith only [mul_le_mul_of_nonneg_left hh ha]

theorem Scale.overload_rate (s : Scale L N g h) (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    (p : Landscape L) (hn : ∀ x, 0 ≤ p x) (hm : ∀ x, p x ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1/10000) (hk : 11/10 * (rho L N * ∑ x, p x) ≤ K)
    (hd : ∀ x, 2*a^2 * fgrad p x ≤ g*rho L N / 200000)
    (he : 2*a^2 * ∑ x, fgrad p x ≤ g*rho L N / 200000 / 200 * ∑ x, p x) :
    canonicalProb (N := N) g β⁻¹ (fun m => K ≤ countW p m) ≤ Real.exp (-(a*K/8)) := by
  have hp := mul_nonneg s.ρ.le (sum_nonneg (s := univ) fun x _ => hn x)
  apply (s.overload hl hb p hn hm ha ha' (by linarith only [hk,hp]) hd he).trans
  rw [mul_assoc (1016/1000:ℝ)]
  exact BH.overload_rate ha ha' hp hk

end BH

end

/-!
## Lower deviations for compact test functions with an integrated gradient bound
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem count_neg (p : Landscape L) (m : Fock L N) : countW (-p) m = -countW p m := by
  simp only [countW, Pi.neg_apply,neg_mul,sum_neg_distrib]

theorem fgrad_neg (p : Landscape L) (x : Site L) : fgrad (-p) x = fgrad p x := by
  simp only [fgrad,Pi.neg_apply,neg_sub_neg,sub_sq_comm (p x)]

theorem lower_deviation (N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 < β)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (ha' : a ≤ β*d/2)
    (p : Landscape L) (hn : ∀ x, 0 ≤ p x) (hp : ∀ x y, a * |p y - p x| ≤ 1/2)
    (w : Landscape L) (hw : ∀ x, 2*a^2 * fgrad p x + w x ≤ d * p x)
    {C : ℝ} (hc : 0 ≤ C) (hC : 2*d*C ≤
      pot (extH N g w) β - pot (extH N g (0 : Landscape L)) β) :
    canonicalProb (N := N) g β⁻¹ (fun m => countW p m ≤ C/2) ≤ Real.exp (-(a*C)) := by
  have hp' (x y) : a * |(-p) y - (-p) x| ≤ 1/2 := by
    rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg]
    exact hp y x
  have hw' (x) : 2*a^2 * fgrad (-p) x + w x ≤ -d * (-p) x := by
    rw [fgrad_neg,Pi.neg_apply,neg_mul_neg]
    exact hw x
  have hi : β * (-d * (-C) + pot (extH N g (0 : Landscape L)) β - pot (extH N g w) β) +
      2*a*0 ≤ -(β*d*C) := by linarith only [mul_le_mul_of_nonneg_left hC hb.le]
  have hh := decay_compare (stoppedMean N g β (-p) 0) _ (stopped_deriv N g β (-p) 0)
    (stopped_init N g β (-p) 0).le ha ha' (show 0 ≤ 2*C by positivity) (by
      intro r hr
      have hh := stopped_exp N g hb hr.1 hr.2 hd (-p) (le_refl 0) hp' w hw' (-C) _ hi
      rw [show β*d/2*(2*C) = β*d*C by ring]
      linarith only [hh])
  have hs : Real.exp (-(a*C)) *
      canonicalProb (N := N) g β⁻¹ (fun m => countW p m ≤ C/2) ≤ stoppedMean N g β (-p) 0 a := by
    rw [stoppedMean,testAvg_diag,ext_state L N g hb,canonicalProb,mul_sum]
    refine sum_le_sum fun m _ => ?_
    have hq := Gibbs_pos_diag g hb.le (0 : Landscape L) m
    rw [ext_state L N g hb] at hq
    split_ifs with hm
    · rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ hq
      rw [stopped,count_neg,min_eq_left (neg_nonpos.mpr (countW_nonneg hn m)),
        sq,← Real.exp_add,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hm ha]
    rw [mul_zero]
    exact mul_nonneg hq (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-(a*C)))
  rw [← Real.exp_add,show -(a*C) + -(a*C) = -(a*(2*C)) by ring]
  exact hs.trans hh

variable {g h β a : ℝ}

theorem Scale.underload (s : Scale L N g h) (hl : 2*h ≤ L+3) (hb : 2^18*h^2 ≤ β)
    (p q : Landscape L) (hp : ∀ x, 0 ≤ p x) (hn : ∀ x, 0 ≤ q x) (hm : ∀ x, q x ≤ 1)
    (hf : ∑ x, fgrad p x ≤ 3/2*(g*rho L N)*weightSize p)
    (hq : ∀ x, price p (g*rho L N/100000) (g*rho L N) x ≤ 5*(g*rho L N)*q x)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hd : ∀ x, 2*a^2 * fgrad q x ≤ g*rho L N / 100000)
    (he : 2*a^2 * ∑ x, fgrad q x ≤ g*rho L N / 100000 / 140 * weightSize p) :
    canonicalProb (N := N) g β⁻¹ (fun m => countW q m ≤ rho L N * weightSize p / 50 / 2) ≤
      Real.exp (-(a * (rho L N * weightSize p / 50))) := by
  let u := g*rho L N/100000
  let v := fun x => 2*a^2*fgrad q x
  let w := fun x => u*q x - v x
  have hh := s.pos
  have hβ : h^2 ≤ β := by linarith only [hb,sq_nonneg h]
  have ht := (pow_pos s.pos 2).trans_le hβ
  have hu := mul_pos s.coupling s.ρ
  have hz : 0 ≤ u := div_nonneg hu.le (by norm_num)
  have hx : 1 ≤ β*u := by
    unfold u
    linarith only [mul_le_mul_of_nonneg_right hb hu.le,s.identity]
  have hv (x) : 0 ≤ v x := mul_nonneg (by positivity) (fgrad_pos q x)
  have hw (x) : |w x| ≤ u := by
    rw [abs_le]
    have hh' := mul_le_of_le_one_right hz (hm x)
    have hk : v x ≤ u := hd x
    unfold w
    constructor <;> linarith only [mul_nonneg hz (hn x),hh',hk,hv x]
  have hs : 0 ≤ weightSize p := sum_nonneg fun _ _ => sq_nonneg _
  have hρ := s.ρ
  refine lower_deviation N g ht ha hz (by linarith only [ha',hx]) q hn ?_ w ?_
    (by positivity) ?_
  · intro x y
    have he' : |q y - q x| ≤ 1 := abs_le.mpr
      ⟨by linarith only [hn y,hm x],by linarith only [hn x,hm y]⟩
    exact (mul_le_of_le_one_right ha he').trans ha'
  · intro x
    unfold w v
    exact le_of_eq (by ring)
  have h₁ := s.profile_raise (by linarith only [hl,hh]) hβ p q hp hn hm hf hq
  have h₂ := s.field_gap hl hb w hw v hv
  rw [show w+v = (fun x => g*rho L N /100000*q x) by
      ext x; exact sub_add_cancel _ _] at h₂
  have hv' : ∑ x, v x ≤ u / 140 * weightSize p := by
    unfold v
    rw [← mul_sum]
    exact he
  unfold u at *
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hv' hρ.le,
    mul_nonneg (mul_nonneg hu.le hρ.le) hs]

end BH

end

/-!
## One-dimensional discrete cutoffs, including the closing bond
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

abbrev Coord (L : ℕ) := ZMod (L+3)

def ramp (a b c k : ℕ) := min b (min (k-a) (c-k))

def strip (L a b c : ℕ) (z : Coord L) := (ramp a b c z.val : ℝ) / b

theorem strip_unit (a b c : ℕ) (z : Coord L) :
    0 ≤ strip L a b c z ∧ strip L a b c z ≤ 1 := by
  unfold strip
  exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast min_le_left _ _) (Nat.cast_nonneg _)⟩

theorem strip_edge (a b c : ℕ) (hc : c < L+3) (z : Coord L) :
    |strip L a b c (z+1) - strip L a b c z| ≤ 1/(b:ℝ) := by
  unfold strip
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have : Fact (1 < L+3) := ⟨by omega⟩
  have he : (z+1).val = z.val + 1 ∨ (z+1).val = 0 ∧ z.val + 1 = L+3 := by
    by_cases h : z.val + 1 < L+3
    · left
      rw [ZMod.val_add_of_lt,ZMod.val_one]
      rw [ZMod.val_one]
      exact h
    have ht := ZMod.val_lt z
    have hm : z.val+1 = L+3 := by omega
    right
    refine ⟨?_,hm⟩
    rw [ZMod.val_add,ZMod.val_one,hm,Nat.mod_self]
  rw [abs_le]
  have h₁ : ramp a b c z.val ≤ ramp a b c (z+1).val + 1 := by unfold ramp; omega
  have h₂ : ramp a b c (z+1).val ≤ ramp a b c z.val + 1 := by unfold ramp; omega
  constructor
  · have := Nat.cast_le (α := ℝ) |>.mpr h₁
    push_cast at this
    linarith
  have := Nat.cast_le (α := ℝ) |>.mpr h₂
  push_cast at this
  linarith

theorem coord_sum {n : ℕ} (hn : n ≤ L+3) (f : Coord L → ℝ)
    (hf : ∀ x, n ≤ x.val → f x = 0) :
    ∑ x, f x = ∑ k ∈ range n, f k := by
  let e : ℕ → Coord L := fun k => k
  have hv (i : ℕ) (hi : i ∈ range n) : (e i).val = i :=
    ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hn)
  have he : Set.InjOn e (range n) := fun i hi j hj h =>
    (hv i hi).symm.trans ((congrArg ZMod.val h).trans (hv j hj))
  change _ = ∑ k ∈ range n, f (e k)
  rw [← sum_image he]
  refine (sum_subset (subset_univ _) ?_).symm
  intro x _ hx
  apply hf
  exact le_of_not_gt fun ht =>
    hx (mem_image.mpr ⟨x.val,mem_range.mpr ht,ZMod.natCast_zmod_val x⟩)

theorem strip_zero (a b c : ℕ) (z : Coord L) (hz : z.val ≤ a ∨ c ≤ z.val) :
    strip L a b c z = 0 := by
  unfold strip
  rw [show ramp a b c z.val = 0 by unfold ramp; omega, Nat.cast_zero,zero_div]

theorem strip_flat {a b c : ℕ} (_hc : c < L+3) (z : Coord L)
    (hz : z.val < a ∨ c ≤ z.val) :
    strip L a b c (z+1) - strip L a b c z = 0 := by
  rw [strip_zero a b c z (by omega), sub_zero]
  apply strip_zero
  have : Fact (1 < L+3) := ⟨by omega⟩
  rw [ZMod.val_add,ZMod.val_one]
  have := ZMod.val_lt z
  by_cases h : z.val + 1 < L+3
  · rw [Nat.mod_eq_of_lt h]
    omega
  rw [show z.val+1 = L+3 by omega, Nat.mod_self]
  omega

def lineEnergy (v : Coord L → ℝ) := ∑ x, (v (x+1)-v x)^2

theorem strip_energy {a b c : ℕ} (ha : a ≤ c) (hc : c < L+3) :
    lineEnergy (strip L a b c) ≤ ((c:ℝ)-a) * (1/(b:ℝ))^2 := by
  unfold lineEnergy
  rw [coord_sum hc.le (fun z => (strip L a b c (z+1)-strip L a b c z)^2)
    (by intro z hz; rw [strip_flat hc z (Or.inr hz),zero_pow (by decide)])]
  have ht : ∀ z : Coord L, (strip L a b c (z+1)-strip L a b c z)^2 ≤ (1/(b:ℝ))^2 :=
    fun z => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (strip_edge a b c hc z) 2
  have hu (k : ℕ) (hk : k ∈ range a) :
      (strip L a b c ((k:Coord L)+1)-strip L a b c (k:Coord L))^2 = 0 := by
    have hh := mem_range.mp hk
    have he : (k:Coord L).val < a := by rw [ZMod.val_natCast_of_lt (by omega)];exact hh
    rw [strip_flat hc _ (Or.inl he),zero_pow (by decide)]
  rw [show range c = range (a+(c-a)) by rw [Nat.add_sub_of_le ha],sum_range_add,
    sum_congr rfl hu,sum_const_zero,zero_add]
  apply (sum_le_sum fun k _ => ht ((a+k:ℕ) : Coord L)).trans
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub ha]

theorem square_prefix (n : ℕ) :
    (∑ i ∈ range n, (i:ℝ)^2) = n * (n-1:ℝ) * (2*n-1:ℝ)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

def lineSize (v : Coord L → ℝ) := ∑ x, v x^2

theorem strip_size_upper (a b : ℕ) {c : ℕ} (hc : c < L+3) :
    lineSize (strip L a b c) ≤ c := by
  rw [lineSize,coord_sum hc.le _ (by
    intro z hz; rw [strip_zero a b c z (Or.inr hz),zero_pow (by decide)])]
  apply le_trans (sum_le_sum (s := range c) fun i _ =>
    pow_le_one₀ (strip_unit a b c (i:Coord L)).1 (strip_unit a b c _).2)
  simp

theorem triangle_sum (b : ℕ) :
    (∑ i ∈ range b, (i:ℝ)^2) + (∑ i ∈ range b, ((b-i:ℕ):ℝ)^2) =
    (2*(b:ℝ)^3 + b) / 3 := by
  have he (i) (hi : i ∈ range b) : ((b-(b-1-i):ℕ):ℝ)^2 = ((i:ℝ)+1)^2 := by
    have := mem_range.mp hi
    rw [show b-(b-1-i) = i+1 by omega,Nat.cast_succ]
  rw [← sum_range_reflect (fun i => ((b-i:ℕ):ℝ)^2),sum_congr rfl he]
  have hh := sum_range_succ' (fun i => (i:ℝ)^2) b
  simp only [Nat.cast_succ,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),add_zero,
    square_prefix] at hh
  rw [← hh,square_prefix]
  ring

theorem triangle_size {a b : ℕ} (hb : 0 < b) (hc : a+(b+b) < L+3) :
    2*(b:ℝ)/3 ≤ lineSize (strip L a b (a+(b+b))) := by
  let c := a+(b+b)
  let F (i : ℕ) := strip L a b c (i:Coord L) ^ 2
  have he : lineSize (strip L a b c) = ∑ i ∈ range c, F i := by
    refine coord_sum hc.le _ ?_
    intro x hx
    rw [strip_zero a b c x (Or.inr hx),zero_pow (by decide)]
  change _ ≤ lineSize (strip L a b c)
  rw [he,show c = a+(b+b) from rfl,sum_range_add,sum_range_add]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => sq_nonneg _) ?_
  have hu (i) (hi : i ∈ range b) : F (a+i) = (i:ℝ)^2 / b^2 := by
    have := mem_range.mp hi
    unfold F strip c
    rw [ZMod.val_natCast_of_lt (by omega),show ramp a b (a+(b+b)) (a+i) = i by
      unfold ramp; omega,div_pow]
  have hv (i) (hi : i ∈ range b) : F (a+(b+i)) = ((b-i:ℕ):ℝ)^2 / b^2 := by
    have := mem_range.mp hi
    unfold F strip c
    rw [ZMod.val_natCast_of_lt (by omega),
      show ramp a b (a+(b+b)) (a+(b+i)) = b-i by unfold ramp; omega,div_pow]
  rw [sum_congr rfl hu,sum_congr rfl hv,← sum_div,← sum_div,← add_div,triangle_sum,
    le_div_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) b]

end BH

end
