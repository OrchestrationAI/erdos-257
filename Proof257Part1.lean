module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Fibonacci
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- Prelude257 -/
section

end

/- Branch257 -/
section
/- Formal commutative monomials in descending order of stages (lines 180–206).
   Each triple stores the exponents of alpha, Delta and Q. -/
open Finset
namespace E257.Branch

abbrev Word := List (ℕ × ℕ × ℕ)
def times (a b : Word) : Word := List.zipWith (· + ·) a b

/-- The linear branch or the product of two independent previous monomials. -/
def mono (L : ℕ) : ℕ → Finset Word
  | 0 => {[]}
  | k+1 => (mono L k).image (fun x => (1,0,0) :: x) ∪
      ((range L) ×ˢ (mono L k ×ˢ mono L k)).image
        (fun z => (0,1,z.1) :: times z.2.1 z.2.2)

/-- Possible exponent records starting with w factors. -/
def codes (L : ℕ) : ℕ → ℕ → Finset Word
  | 0, _ => {[]}
  | k+1, w => (range (w+1)).biUnion fun u =>
      ((range ((L-1)*u+1)) ×ˢ codes L k (w+u)).image
        (fun z => (w-u,u,z.1) :: z.2)

theorem next {L k w u v : ℕ} {x : Word} (h : u ≤ w) (hv : v ≤ (L-1)*u)
    (hx : x ∈ codes L k (w+u)) :
    (w-u,u,v) :: x ∈ codes L (k+1) w := by
  rw [codes]
  exact mem_biUnion.mpr ⟨u,mem_range.mpr (by omega),
    mem_image.mpr ⟨(v,x),mem_product.mpr ⟨mem_range.mpr (by omega),hx⟩,rfl⟩⟩

theorem multiply {L k w w' : ℕ} {x y : Word}
    (hx : x ∈ codes L k w) (hy : y ∈ codes L k w') :
    times x y ∈ codes L k (w+w') := by
  induction k generalizing w w' x y with
  | zero => simp [codes] at hx hy; simp [hx,hy,times,codes]
  | succ k ih =>
    rw [codes] at hx hy
    obtain ⟨a,ha,ha'⟩ := mem_biUnion.mp hx
    obtain ⟨c,hc,hc'⟩ := mem_biUnion.mp hy
    obtain ⟨⟨v,X⟩,hX,rfl⟩ := mem_image.mp ha'
    obtain ⟨⟨t,Y⟩,hY,rfl⟩ := mem_image.mp hc'
    simp only [mem_product,mem_range] at hX hY ha hc
    change (w-a+(w'-c),a+c,v+t) :: times X Y ∈ _
    rw [show w-a+(w'-c) = w+w'-(a+c) by omega]
    apply next (by omega) (by rw [mul_add]; omega)
    rw [show w+w'+(a+c) = w+a+(w'+c) by omega]
    exact ih hX.2 hY.2

theorem encode (L k : ℕ) : mono L k ⊆ codes L k 1 := by
  induction k with
  | zero => simp [mono,codes]
  | succ k ih =>
    intro x hx
    rw [mono,mem_union] at hx
    rcases hx with h|h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact next (w:=1) (u:=0) (by decide) (by simp) (ih hy)
    · obtain ⟨⟨v,y,z⟩,ht,rfl⟩ := mem_image.mp h
      simp only [mem_product,mem_range] at ht
      exact next (w:=1) (u:=1) le_rfl (by simp; omega) (multiply (ih ht.2.1) (ih ht.2.2))

def cost (L w : ℕ) := (w+1)*((L-1)*w+1)
theorem count (L k h w : ℕ) (hw : w ≤ 2^h) :
    (codes L k w).card ≤ ∏ r ∈ range k, cost L (2^(h+r)) := by
  induction k generalizing w h with
  | zero => simp [codes]
  | succ k ih =>
    let B := ∏ r ∈ range k, cost L (2^(h+1+r))
    rw [codes,prod_range_succ']
    refine le_trans card_biUnion_le ?_
    refine le_trans (sum_le_card_nsmul _ _ (((L-1)*2^h+1)*B) ?_) ?_
    · intro u hu
      have hu' := mem_range.mp hu
      refine le_trans card_image_le ?_
      rw [card_product,card_range]
      exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
        (ih (h+1) (w+u) (by rw [pow_succ]; omega))
    · have eq : (∏ r ∈ range k, cost L (2^(h+(r+1)))) = B :=
        prod_congr rfl (fun r _ => by rw [show h+(r+1)=h+1+r by omega])
      rw [eq,add_zero,card_range,smul_eq_mul]
      calc
        _ ≤ (2^h+1)*(((L-1)*2^h+1)*B) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by unfold cost; ring

theorem monomial_bound (L k : ℕ) :
    (mono L k).card ≤ ∏ r ∈ range k, (2^r+1)*((L-1)*2^r+1) := by
  refine (card_le_card (encode L k)).trans ?_
  simpa [cost] using count L k 0 1 (by simp)

theorem closed_form {L : ℕ} (hp : 0 < L) (k : ℕ) :
    (mono L k).card ≤ (2*L)^k * 2^(k*(k-1)) := by
  refine (monomial_bound L k).trans ?_
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ]
    have h : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
    have ht : (L-1)*2^k+1 ≤ L*2^k := by
      rw [Nat.sub_mul,one_mul]
      have := Nat.mul_le_mul_right (2^k) hp
      omega
    calc
      _ ≤ ((2*L)^k * 2^(k*(k-1))) * (2*2^k * (L*2^k)) :=
        Nat.mul_le_mul ih (Nat.mul_le_mul (by omega) ht)
      _ = _ := by
        have e : (k+1)*(k+1-1) = k*(k-1)+k+k := by
          cases k with
          | zero => decide
          | succ k => simp only [Nat.add_sub_cancel]; ring
        rw [e,pow_succ (2*L),pow_add,pow_add]
        ring
end E257.Branch
end

/- Separation257 -/
section
open Finset E257.Branch
namespace E257.SmallRadix
/- Natural-number evaluation in descending stage order. The third
   exponent is zero at every position of a code for the reduced alphabet. -/
def value (a d : ℕ → ℕ) : ℕ → Word → ℕ
  | 0, _ => 1
  | _+1, [] => 1
  | k+1, (r,t,_)::xs => a k ^ r * d k ^ t * value a d k xs

theorem split {x : Word} {k w : ℕ} (hx : x ∈ codes 1 (k+1) w) :
    ∃ u ≤ w, ∃ y ∈ codes 1 k (w+u), x = (w-u,u,0)::y := by
  rw [codes] at hx
  obtain ⟨u,hu,hu'⟩ := mem_biUnion.mp hx
  obtain ⟨⟨v,y⟩,hy,rfl⟩ := mem_image.mp hu'
  simp only [mem_product,mem_range] at hy hu
  have : v = 0 := by simpa using hy.1
  subst v
  exact ⟨u,by omega,y,hy.2,rfl⟩

variable {a d : ℕ → ℕ}

theorem evaluate_product {k w w' : ℕ} {x y : Word}
    (hx : x ∈ codes 1 k w) (hy : y ∈ codes 1 k w') :
    value a d k (times x y) = value a d k x * value a d k y := by
  induction k generalizing w w' x y with
  | zero => simp [value]
  | succ k ih =>
    obtain ⟨u,_,xs,hxs,rfl⟩ := split hx
    obtain ⟨v,_,ys,hys,rfl⟩ := split hy
    change value a d (k+1) ((w-u+(w'-v),u+v,0)::times xs ys) = _
    rw [value,value,value,ih hxs hys,pow_add,pow_add]
    ring

theorem magnitude {A k w : ℕ} {x : Word} (hx : x ∈ codes 1 k w)
    (hA : 1 ≤ A) (ha : ∀ i < k, 1 ≤ a i ∧ a i ≤ A)
    (hd : ∀ i < k, 1 ≤ d i ∧ d i ≤ A) :
    1 ≤ value a d k x ∧ value a d k x ≤ A ^ ((2^k-1)*w) := by
  induction k generalizing w x with
  | zero => simp [value]
  | succ k ih =>
    obtain ⟨u,hu,xs,hy,rfl⟩ := split hx
    obtain ⟨h0,h1⟩ := ih hy (fun i hi => ha i (by omega)) (fun i hi => hd i (by omega))
    obtain ⟨ha1,ha2⟩ := ha k (by omega)
    obtain ⟨hd1,hd2⟩ := hd k (by omega)
    rw [value]
    constructor
    · exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos ha1) (Nat.pow_pos hd1)) h0
    · refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ha2 (w-u))
        (Nat.pow_le_pow_left hd2 u)) h1).trans ?_
      rw [← pow_add,← pow_add,Nat.sub_add_cancel hu,pow_succ]
      apply Nat.pow_le_pow_right hA
      have h : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
      calc
        _ ≤ w + (2^k-1)*(w+w) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
        _ = _ := by rw [mul_add,← add_assoc,← one_add_mul,
                          Nat.add_sub_of_le h,← add_mul]; congr 1; omega

theorem head_gap {w u v A D X Y L : ℕ} (hu : u < v) (hv : v ≤ w) (hx : 1 ≤ X)
    (h : D * (L * Y) ≤ A) (hd : D ≤ A) :
    L * (A^(w-v) * D^v * Y) ≤ A^(w-u) * D^u * X := by
  have hg : D^(v-u) * (L*Y) ≤ A^(v-u) := by
    rw [show v-u = v-u-1+1 by omega,pow_succ,pow_succ,mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hd _) h
  calc
    _ = A^(w-v) * D^u * (D^(v-u) * (L*Y)) := by
      rw [show D^v = D^u * D^(v-u) by rw [← pow_add,Nat.add_sub_of_le hu.le]]
      ring
    _ ≤ A^(w-v) * D^u * A^(v-u) := Nat.mul_le_mul_left _ hg
    _ = A^(w-u)*D^u := by
      rw [mul_right_comm,← pow_add,show w-v+(v-u)=w-u by omega]
    _ ≤ _ := Nat.le_mul_of_pos_right _ hx

/-- The prior-symbol scale and the required offset at each level.
    Stage i+1 in the manuscript has zero-based index i in this statement. -/
structure Spaced (a d B : ℕ → ℕ) (s L : ℕ) : Prop where
  base : 1 ≤ L
  size : ∀ i < s, 1 ≤ B i
  first : ∀ i < s, 1 ≤ d i
  top : ∀ i < s, d i * (L * B i ^ (2^(s+1))) ≤ a i
  old : ∀ i < s, ∀ j < i, 1 ≤ a j ∧ a j ≤ B i ∧ 1 ≤ d j ∧ d j ≤ B i

theorem separated {B : ℕ → ℕ} {s L k w : ℕ} (h : Spaced a d B s L)
    (hk : k ≤ s) (hw : 2^k*w ≤ 2^(s+1)) {x y : Word}
    (hx : x ∈ codes 1 k w) (hy : y ∈ codes 1 k w) (hne : x ≠ y) :
    L * value a d k x ≤ value a d k y ∨ L * value a d k y ≤ value a d k x := by
  induction k generalizing w x y with
  | zero => simp [codes] at hx hy; exact (hne (hx.trans hy.symm)).elim
  | succ k ih =>
    obtain ⟨u,hu,xs,hxs,rfl⟩ := split hx
    obtain ⟨v,hv,ys,hys,rfl⟩ := split hy
    have bound {t : ℕ} (ht : t ≤ w) : 2^k * (w+t) ≤ 2^(s+1) := by
      rw [pow_succ,mul_assoc,two_mul] at hw
      exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left ht _)).trans hw
    have h0 := h.size k hk
    have gap {t : ℕ} (ht : t ≤ w) {z : Word} (hz : z ∈ codes 1 k (w+t)) :
        1 ≤ value a d k z ∧ d k * (L * value a d k z) ≤ a k := by
      obtain ⟨hz1,hz2⟩ := magnitude (a:=a) (d:=d) hz h0
        (fun i hi => ⟨(h.old k hk i hi).1,(h.old k hk i hi).2.1⟩)
        (fun i hi => (h.old k hk i hi).2.2)
      have e := (Nat.mul_le_mul_right (w+t) (Nat.sub_le (2^k) 1)).trans (bound ht)
      exact ⟨hz1,(Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (hz2.trans (Nat.pow_le_pow_right h0 e)))).trans (h.top k hk)⟩
    obtain ⟨hx1,hx2⟩ := gap hu hxs
    obtain ⟨hy1,hy2⟩ := gap hv hys
    have hda : d k ≤ a k :=
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos h.base hx1)).trans hx2
    rw [value,value]
    rcases lt_trichotomy u v with huv|rfl|hvu
    · exact Or.inr (head_gap huv hv hx1 hy2 hda)
    · have hn : xs ≠ ys := by intro he; subst ys; contradiction
      rw [mul_left_comm L, mul_left_comm L (_ * _) (value a d k ys)]
      exact (ih (by omega) (bound hu) hxs hys hn).imp
        (Nat.mul_le_mul_left _) (Nat.mul_le_mul_left _)
    · exact Or.inl (head_gap hvu hu hy1 hx2 hda)

theorem single_gap {B : ℕ → ℕ} {s L k : ℕ} (h : Spaced a d B s L) (hk : k ≤ s)
    {x y : Word} (hx : x ∈ mono 1 k) (hy : y ∈ mono 1 k) (hne : x ≠ y) :
    L * value a d k x ≤ value a d k y ∨ L * value a d k y ≤ value a d k x := by
  apply separated h hk _ (encode _ _ hx) (encode _ _ hy) hne
  rw [mul_one]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem product_gap {B : ℕ → ℕ} {s L k : ℕ} (h : Spaced a d B s L) (hk : k ≤ s)
    {x y z t : Word} (hx : x ∈ mono 1 k) (hy : y ∈ mono 1 k)
    (hz : z ∈ mono 1 k) (ht : t ∈ mono 1 k) (hne : times x y ≠ times z t) :
    L * (value a d k x * value a d k y) ≤ value a d k z * value a d k t ∨
    L * (value a d k z * value a d k t) ≤ value a d k x * value a d k y := by
  have hw : 2^k * (1+1) ≤ (2:ℕ)^(s+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by decide) hk)
  have hx' := encode _ _ hx
  have hy' := encode _ _ hy
  have hz' := encode _ _ hz
  have ht' := encode _ _ ht
  rw [← evaluate_product hx' hy', ← evaluate_product hz' ht']
  exact separated h hk hw (multiply hx' hy') (multiply hz' ht') hne

theorem offset_gap {A D L C n m : ℕ} (hL : L ≤ A) (hA : 1 ≤ A)
    (he : n+1 ≤ m) (hc : A^m ≤ C) :
    D * (L * A^n) ≤ 1+D*C := by
  have h : L * A^n ≤ C := by
    refine (Nat.mul_le_mul_right _ hL).trans ?_
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right hA he).trans hc
  exact (Nat.mul_le_mul_left D h).trans (Nat.le_add_left _ _)
end E257.SmallRadix
end

/- Threshold257 -/
section
open Real Filter
namespace E257.Branch
noncomputable section

theorem example_margin : log 2 * (1.201:ℝ)^2 < 0.9999 := by
  linarith [log_two_lt_d9]

theorem example_parameter : (1.2:ℝ) < 1 / √(log 2) := by
  have hp := log_pos (show (1:ℝ) < 2 by norm_num)
  apply (lt_div_iff₀ (sqrt_pos_of_pos hp)).mpr
  nlinarith [log_two_lt_d9, sq_sqrt hp.le]

theorem growth {L l : ℕ} {K γ β : ℝ} (hL : 0 < L) (hK : 1 ≤ K)
    (hs : (l:ℝ) ≤ γ * √(log K))
    (hc : γ * log (2*L) ≤ (β - log 2 * γ^2) * √(log K)) :
    ((mono L l).card:ℝ) ≤ K^β := by
  have hK' : 0 < K := by linarith
  have hk := log_nonneg hK
  have hlog := log_nonneg (show (1:ℝ) ≤ 2*L by
    have hh : (1:ℝ) ≤ L := by exact_mod_cast hL
    linarith)
  have h2 := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have hle : ((mono L l).card:ℝ) ≤ (2*(L:ℝ))^l*2^(l*(l-1)) := by
    exact_mod_cast closed_form hL l
  apply hle.trans
  rw [rpow_def_of_pos hK',← log_le_iff_le_exp (by positivity),
    log_mul (by positivity) (by positivity), log_pow,log_pow]
  have hq : ((l*(l-1) : ℕ):ℝ) ≤ (l:ℝ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul_left l (Nat.sub_le l 1)
  have hq' : (l:ℝ)^2 ≤ γ^2 * log K := by
    have he : (l:ℝ)^2 ≤ (γ*√(log K))^2 := by
      nlinarith [show (0:ℝ) ≤ l by positivity]
    rwa [mul_pow,sq_sqrt hk] at he
  have h1 := mul_le_mul_of_nonneg_right hs hlog
  have h3 := mul_le_mul_of_nonneg_right hc (sqrt_nonneg (log K))
  rw [mul_assoc (β - _),mul_self_sqrt hk] at h3
  linarith [mul_le_mul_of_nonneg_right (hq.trans hq') h2]

/-- L may be any positive integer sequence bounded by a constant times log² K. -/
theorem asymptotic {γ β C : ℝ} (hg : 0 < γ) (hb : log 2 * γ^2 < β) (hc : 0 < C) :
    ∀ᶠ k : ℕ in atTop, ∀ L l : ℕ, 0 < L → (L:ℝ) ≤ C * (log k)^2 →
    (l:ℝ) ≤ γ * √(log k) → ((mono L l).card:ℝ) ≤ (k:ℝ)^β := by
  let δ := (β - log 2 * γ^2) / (5*γ)
  have hd : 0 < δ := div_pos (sub_pos.mpr hb) (by positivity)
  have h1 := (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))))
  have h2 := h1.eventually (isLittleO_log_id_atTop.bound hd)
  have h3 := h1.eventually (eventually_gt_atTop (max 1 (log (2*C)/δ)))
  filter_upwards [h2,h3,eventually_gt_atTop 1] with k hk ht hk1
  intro L l hl hL hs
  have hkp : (1:ℝ) < k := by exact_mod_cast hk1
  have hp := log_pos hkp
  let x := √(log k)
  change max 1 (log (2*C)/δ) < x at ht
  obtain ⟨hx,hc'⟩ := max_lt_iff.mp ht
  have hx0 : 0 < x := by linarith
  change ‖log x‖ ≤ δ * ‖x‖ at hk
  rw [Real.norm_eq_abs,Real.norm_eq_abs, abs_of_nonneg (log_pos hx).le,abs_of_pos hx0] at hk
  have hh := (div_lt_iff₀ hd).mp hc'
  apply growth hl hkp.le hs
  have hv : 2*(L:ℝ) ≤ 2*C * x^4 := by
    rw [show x^4 = (log (k:ℝ))^2 from by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt hp.le]]
    linarith
  have hv' := log_le_log (by positivity) hv
  rw [log_mul (x:=2*C) (y:=x^4) (by positivity) (by positivity),log_pow] at hv'
  norm_num at hv'
  have he : 5*γ*δ = β - log 2 * γ^2 := by unfold δ; field_simp
  rw [← he]
  change γ * log (2*L) ≤ 5*γ*δ*x
  nlinarith [mul_le_mul_of_nonneg_left
    (show log (2*L) ≤ 5*δ*x by linarith) hg.le]
end
end E257.Branch
end

/- Arithmetic257 -/
section
/- Local algebra of a stage. Signed shifts and composite labels are allowed. -/
open Finset
namespace E257.Stage

def digit (K B h z : ℤ) : ℤ := 2*h*z - (2*K+3)*B*z + z^2

theorem collision {K B h z z' : ℤ} :
    digit K B h z = digit K B h z' ↔ z = z' ∨ z+z' = (2*K+3)*B - 2*h := by
  rw [← sub_eq_zero,show digit K B h z - digit K B h z' =
    (z-z') * (z+z'-((2*K+3)*B-2*h)) by unfold digit; ring,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem reflection (K B j v x q : ℤ) :
    digit K B (j*B+v) (B*x+q) =
      digit K B (j*B+v) (B*(2*K+3-2*j-x)+(-2*v-q)) := by
  apply collision.mpr
  right
  ring

theorem overlap {A B C : Finset ℤ} (hA : A ⊆ C) (hB : B ⊆ C)
    (he : A.card = B.card) (hg : 4*C.card ≤ 5*A.card) :
    3*A.card ≤ 4*(A ∩ B).card := by
  have h := card_le_card (union_subset hA hB)
  have h' := card_union_add_card_inter A B
  omega

def Rough (M d : ℕ) := ∀ p : ℕ, Nat.Prime p → p ∣ d → M < p

theorem small_coprime {M d : ℕ} {x : ℤ} (hr : Rough M d) (hx : x ≠ 0)
    (hb : x.natAbs ≤ M) : d.Coprime x.natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp hpd hpx
  exact not_lt.mpr ((Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hpx).trans hb) (hr p hp hpd)

theorem shifted_coprime {d : ℕ} {x z : ℤ} (hd : ↑d ∣ z)
    (hc : Nat.Coprime d x.natAbs) : Nat.Coprime d (z+x).natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp hpd hpx
  have hpp : (p:ℤ) ∣ z := (Int.natCast_dvd_natCast.mpr hpd).trans hd
  have h : (p:ℤ) ∣ x := by
    simpa using dvd_sub (Int.natCast_dvd.mpr hpx) hpp
  have hh := Nat.dvd_gcd hpd (Int.natCast_dvd.mp h)
  rw [hc.gcd_eq_one] at hh
  exact hp.not_dvd_one hh

/-- A squared-label congruence plus an input shift gives the exact label
    factor and a coprime quotient. -/
theorem exact_label {M d : ℕ} {h n c : ℤ} (hr : Rough M d) (hh : h ≠ 0)
    (hb : h.natAbs ≤ M) (hclass : (d:ℤ)^2 ∣ n-c) :
    ∃ q : ℤ, n + ((d:ℤ)*h-c) = (d:ℤ)*q ∧ Nat.Coprime d q.natAbs := by
  obtain ⟨r,hr'⟩ := hclass
  exact ⟨(d:ℤ)*r+h,by linear_combination hr',
    shifted_coprime (dvd_mul_right _ _) (small_coprime hr hh hb)⟩

/-- Formula at lines 238–242. Compare an output y' in the other class to y.
    When they differ by Delta times a nonzero small integer, no prime of the
    other label can divide y. -/
theorem competitor {M d Δ : ℕ} {h n c y r : ℤ} (hr : Rough M d)
    (hd : d.Coprime Δ) (hh : h ≠ 0) (hb : h.natAbs ≤ M)
    (hclass : (d:ℤ)^2 ∣ n-c)
    (he : y = n + ((d:ℤ)*h-c) + Δ*r) (hs : r.natAbs ≤ M) :
    (r = 0 ∧ ∃ q : ℤ, y = (d:ℤ)*q ∧ Nat.Coprime d q.natAbs) ∨
    (r ≠ 0 ∧ Nat.Coprime d y.natAbs) := by
  obtain ⟨q,hq,hcop⟩ := exact_label hr hh hb hclass
  rw [he,hq]
  by_cases h0 : r = 0
  · exact Or.inl ⟨h0,q,by simp [h0],hcop⟩
  · refine Or.inr ⟨h0,shifted_coprime (dvd_mul_right _ _) ?_⟩
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.coprime_mul_iff_right.mpr ⟨hd,small_coprime hr h0 hs⟩

theorem difference (Δ C U V U' V' h : ℤ) :
    ((1+Δ*(C+U))*h-Δ*V) - ((1+Δ*(C+U'))*h-Δ*V') =
    Δ*((U-U')*h-(V-V')) := by ring

theorem disjoint_labels {M a b Δ : ℕ} {u : ℤ} (hr : Rough M a)
    (hd : a.Coprime Δ) (hu : u ≠ 0) (hs : u.natAbs ≤ M)
    (he : (b:ℤ) = a + Δ*u) : a.Coprime b := by
  have hh : a.Coprime ((Δ:ℤ)*u).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.coprime_mul_iff_right.mpr ⟨hd,small_coprime hr hu hs⟩
  have h := shifted_coprime (dvd_refl (a:ℤ)) hh
  rwa [← he,Int.natAbs_natCast] at h
end E257.Stage
end

/- SmallRadix257 -/
section
open Finset Real Filter
namespace E257.SmallRadix
noncomputable section

/-- With the radix in the coefficients, the stage alphabet is mono 1.
    Its third exponent is always zero. -/
theorem reduced_bound (k : ℕ) :
    (Branch.mono 1 k).card ≤ ∏ r ∈ range k, (2^r + 1) := by
  simpa using Branch.monomial_bound 1 k

theorem square_bound (k : ℕ) :
    (Branch.mono 1 k).card ^ 2 ≤ 2^(k*(k+1)) := by
  refine (Nat.pow_le_pow_left (reduced_bound k) 2).trans ?_
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ,mul_pow]
    have h : (2:ℕ)^k + 1 ≤ 2^(k+1) := by
      rw [pow_succ]
      have := Nat.one_le_pow k 2 (by decide)
      omega
    refine (Nat.mul_le_mul ih (Nat.pow_le_pow_left h 2)).trans ?_
    rw [← pow_mul,← pow_add,show k*(k+1)+(k+1)*2 = (k+1)*(k+1+1) by ring]

theorem candidate_constant :
    (1.6986:ℝ) < √(2 / log 2) ∧ √(2 / log 2) < (1.6987:ℝ) := by
  have hp := log_pos (show (1:ℝ) < 2 by norm_num)
  have h1 : (1.6986:ℝ)^2 < 2 / log 2 :=
    (lt_div_iff₀ hp).mpr (by linarith [log_two_lt_d9])
  have h2 : 2 / log 2 < (1.6987:ℝ)^2 :=
    (div_lt_iff₀ hp).mpr (by linarith [log_two_gt_d9])
  have h3 := sq_sqrt (by positivity : 0 ≤ 2 / log 2)
  constructor <;> nlinarith [sqrt_nonneg (2 / log 2)]

theorem reduced_asymptotic {γ β : ℝ}
    (hb : log 2 / 2 * γ^2 < β) :
    ∀ᶠ k : ℕ in atTop, ∀ l : ℕ, (l:ℝ) ≤ γ * √(log k) →
      ((Branch.mono 1 l).card:ℝ) ≤ (k:ℝ)^β := by
  have hp := log_pos (show (1:ℝ) < 2 by norm_num)
  have hδ : 0 < 2*β - log 2 * γ^2 := by linarith
  have ht := tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [ht.eventually (eventually_gt_atTop (γ * log 2 / (2*β-log 2*γ^2))),
    eventually_gt_atTop 1] with k hk hk1
  intro l hl
  have hk' : (1:ℝ) < k := by exact_mod_cast hk1
  have hk0 : (0:ℝ) < k := by linarith
  have hlog := log_pos hk'
  have h : γ * log 2 / (2*β-log 2*γ^2) < √(log k) := hk
  have ha := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hδ).mp h).le (sqrt_nonneg (log k))
  rw [mul_right_comm (√(log k)),mul_self_sqrt hlog.le] at ha
  have hl2 : (l:ℝ)^2 ≤ γ^2 * log k := by
    have hh : (l:ℝ)^2 ≤ (γ*√(log k))^2 := by
      nlinarith [show (0:ℝ) ≤ l by positivity]
    rwa [mul_pow,sq_sqrt hlog.le] at hh
  have hb' : (2:ℝ)^(l*(l+1)) ≤ ((k:ℝ)^β)^2 := by
    rw [Real.rpow_def_of_pos hk0,← Real.exp_nat_mul,← log_le_iff_le_exp (by positivity),
      log_pow]
    push_cast
    linarith [mul_le_mul_of_nonneg_right (add_le_add hl2 hl) hp.le]
  have hh : ((Branch.mono 1 l).card:ℝ)^2 ≤ (2:ℝ)^(l*(l+1)) := by
    exact_mod_cast square_bound l
  nlinarith [hh.trans hb',Real.rpow_pos_of_pos hk0 β]

/-- The coefficient of the dominant old monomial in the second linear
    factor is positive at every retained depth, even at K+1. -/
theorem weight {K j x y : ℤ} (hk : 1 ≤ K) (hj : K+1 ≤ j) (hx : 1 ≤ x)
    (hy : 1 ≤ y) (hu : x ≤ 4*K+2) (hv : y ≤ 4*K+2) :
    let r := 2*(j-(K+1))+1
    r ≤ 2*j-(2*K+3)+x+y ∧ 2*j-(2*K+3)+x+y ≤ 8*(K+1)*r := by
  intro r
  have hr : 1 ≤ r := by unfold r; omega
  have h := mul_le_mul_of_nonneg_left hr (show 0 ≤ 8*(K+1)-1 by omega)
  unfold r at *
  constructor <;> linarith

/-- A uniform lower bound on the highest nonzero place. Only the lower
    places are bounded. The sign is chosen by exchanging the two choices. -/
theorem leading_digit (f : ℕ → ℝ) (a : ℕ) (Q r M : ℝ) (hr : 0 < r)
    (hM : 0 ≤ M) (hq : 2*M+2 ≤ Q)
    (hi : r ≤ f a) (hlo : ∀ i < a, -(M*r) ≤ f i) :
    0 < ∑ i ∈ range (a+1), Q^i*f i := by
  have hp : 0 < Q := by linarith
  have ht : ∀ n, n ≤ a → -(r/2)*Q^n ≤ ∑ i ∈ range n, Q^i*f i := by
    intro n
    induction n with
    | zero => intro _; simp; linarith
    | succ n ih =>
      intro hn
      rw [sum_range_succ,pow_succ]
      have h := mul_le_mul_of_nonneg_left (hlo n hn) (show 0 ≤ Q^n by positivity)
      have h' := mul_le_mul_of_nonneg_left hq (show 0 ≤ r * Q^n by positivity)
      linarith [ih (by omega),show 0 ≤ r * Q^n by positivity]
  rw [sum_range_succ]
  linarith [ht a le_rfl,mul_le_mul_of_nonneg_left hi (show 0 ≤ Q^a by positivity),
    show 0 < r*Q^a by positivity]

/-- Signs of integer linear combinations survive evaluation whenever the
    leading value dominates the total absolute coefficient mass below it. -/
theorem dominant {ι : Type*} (s : Finset ι) (c v : ι → ℝ)
    (M a V : ℝ) (hM : 0 ≤ M) (ha : 1 ≤ a)
    (hv : ∀ i ∈ s, |v i| ≤ M) (hs : (∑ i ∈ s, |c i|)*M < V) :
    0 < a*V + ∑ i ∈ s, c i*v i := by
  have hnn : 0 ≤ (∑ i ∈ s, |c i|)*M := by positivity
  have ht : |∑ i ∈ s, c i*v i| < V := by
    refine lt_of_le_of_lt ?_ hs
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i hi
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv i hi) (abs_nonneg _)
  have hp := mul_le_mul_of_nonneg_right ha (hnn.trans hs.le)
  linarith [(abs_lt.mp ht).1]

theorem affine_error (a b j : ℤ) :
    a*j+b = (2-j)*(a+b) + (j-1)*(2*a+b) := by ring

theorem radius_transfer (a b j H R : ℤ)
    (hj : 1 ≤ j) (hH : j ≤ H) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |(2-j)*a+(j-1)*b| ≤ 3*H*R := by
  have h₁ : |2-j| ≤ H := by rw [abs_le]; constructor <;> omega
  have h₂ : |j-1| ≤ H := by rw [abs_le]; constructor <;> omega
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hp : 0 ≤ H := by omega
  have hR := (abs_nonneg a).trans ha
  linarith [mul_le_mul h₁ ha (abs_nonneg _) hp, mul_le_mul h₂ hb (abs_nonneg _) hp,
    mul_nonneg hp hR]
end
end E257.SmallRadix
end

/- DigitBox257 -/
section
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {K j m R T r : ℕ} {B : ℤ}

abbrev Digit (ι : Type*) := ℤ × (ι → ℤ)
def cube (ι : Type*) [Fintype ι] (m : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(m:ℤ)) m
def choices (ι : Type*) [Fintype ι] (m T : ℕ) : Finset (Digit ι) :=
  Icc (1:ℤ) T ×ˢ cube ι m
def dot (g v : ι → ℤ) := ∑ i, g i * v i
def z (B : ℤ) (g : ι → ℤ) (p : Digit ι) := B*p.1 + dot g p.2
def error (v : ι → ℤ) (R : ℕ) := ∀ i, |v i| ≤ (R:ℤ)
def inner (m R : ℕ) (v : ι → ℤ) :=
  (cube ι (m-R)).image fun u => (fun i => u i - v i)
def discard (r m R : ℕ) (v : ι → ℤ) :=
  Icc (1:ℤ) r ×ˢ inner m R v

theorem cube_iff {v : ι → ℤ} : v ∈ cube ι m ↔ error v m := by
  simp only [cube,Fintype.mem_piFinset,mem_Icc,error,abs_le]

theorem cube_card (ι : Type*) [Fintype ι] (m : ℕ) :
    (cube ι m).card = (2*m+1)^Fintype.card ι := by
  have he : ((m:ℤ)+1 - -↑m).toNat = 2*m+1 := by omega
  simp only [cube,Fintype.card_piFinset,Int.card_Icc,he,prod_const,card_univ]

theorem choices_card (ι : Type*) [Fintype ι] (m T : ℕ) :
    (choices ι m T).card = T*(2*m+1)^Fintype.card ι := by
  rw [choices,card_product,Int.card_Icc,cube_card]
  rw [show ((T:ℤ)+1-1).toNat = T by omega]

theorem discard_card (m R r : ℕ) (v : ι → ℤ) :
    (discard r m R v).card = r*(2*(m-R)+1)^Fintype.card ι := by
  have hi : Function.Injective (fun u : ι → ℤ => (fun i => u i - v i)) := by
    intro u w he
    funext i
    exact sub_left_inj.mp (congrFun he i)
  rw [discard,card_product,inner,card_image_of_injective _ hi,Int.card_Icc,cube_card,
    show ((r:ℤ)+1-1).toNat = r by omega]

theorem loss (u v d : ℕ) (hu : u ≤ v) :
    v^(d+1) ≤ v*u^d + d*(v-u)*v^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he : v = u+(v-u) := (Nat.add_sub_of_le hu).symm
    calc
      _ ≤ (v*u^d + d*(v-u)*v^d)*v := by rw [pow_succ v (d+1)]; exact Nat.mul_le_mul_right _ ih
      _ = v*u^(d+1) + d*(v-u)*v^(d+1) + (v-u)*v*u^d := by
        calc
          _ = v*u^d*(u+(v-u)) + d*(v-u)*v^(d+1) := by rw [← he]; ring
          _ = _ := by ring
      _ ≤ v*u^(d+1) + d*(v-u)*v^(d+1) + (v-u)*v*v^d :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)) _
      _ = _ := by ring

theorem overlap (m R d : ℕ) (hm : 4*(d+1)*R ≤ m) :
    3*(2*m+1)^d ≤ 4*(2*(m-R)+1)^d := by
  have hr : R ≤ m := by nlinarith
  let v := 2*m+1
  let u := 2*(m-R)+1
  have h1 : u ≤ v := by unfold u v; omega
  have h2 : v-u = 2*R := by unfold u v; omega
  have h3 : 4*d*(v-u) ≤ v := by rw [h2]; unfold v; nlinarith
  have h := loss u v d h1
  rw [pow_succ] at h
  change 3*v^d ≤ 4*u^d
  apply le_of_mul_le_mul_left _ (show 0 < v by unfold v; omega)
  linarith [Nat.mul_le_mul_right (v^d) h3]

theorem discard_sub {v : ι → ℤ} (hv : error v R) (hr : R ≤ m) (ht : r ≤ T) :
    discard r m R v ⊆ choices ι m T := by
  rintro ⟨x,q⟩ h
  obtain ⟨hx,hq⟩ := mem_product.mp h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
  obtain ⟨hl,hh⟩ := mem_Icc.mp hx
  refine mem_product.mpr ⟨mem_Icc.mpr ⟨hl,hh.trans (by exact_mod_cast ht)⟩,cube_iff.mpr ?_⟩
  intro i
  have h1 := cube_iff.mp hu i
  have h2 := hv i
  simp only [abs_le] at h1 h2 ⊢
  omega
end
end E257.Box
end

/- PairDigit257 -/
section
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {K j m R T r : ℕ} {B h : ℤ}

def project (K : ℕ) (B h : ℤ) (g : ι → ℤ) (p : Digit ι) :=
  Stage.digit K B h (z B g p)

theorem reflected (g v : ι → ℤ) (hv : error v R) (hr : R ≤ m)
    (ht : 2*r ≤ T) (he : r+j = K+1) (hh : h = j*B + dot g v)
    (p : Digit ι) (hp : p ∈ discard r m R v) :
    ∃ p' ∈ choices ι m T \ discard r m R v, project K B h g p' = project K B h g p := by
  obtain ⟨x,q⟩ := p
  obtain ⟨hx,hq⟩ := mem_product.mp hp
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
  obtain ⟨hl,hh'⟩ := mem_Icc.mp hx
  let y := 2*(K:ℤ)+3-2*j-x
  let w (i : ι) := -u i-v i
  change (1:ℤ) ≤ x at hl
  change x ≤ (r:ℤ) at hh'
  have hy : (r:ℤ) < y ∧ y ≤ T := by unfold y; omega
  have hw : w ∈ cube ι m := by
    apply cube_iff.mpr
    intro i
    have h1 := cube_iff.mp hu i
    have h2 := hv i
    unfold w
    simp only [abs_le] at h1 h2 ⊢
    omega
  refine ⟨(y,w),mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,hy.2⟩,hw⟩,
    fun h => hy.1.not_ge (mem_Icc.mp (mem_product.mp h).1).2⟩,?_⟩
  have hw' : dot g w = -2*dot g v-dot g (fun i => u i-v i) := by
    unfold dot w
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  subst h
  unfold project z
  simp only [hw']
  exact (Stage.reflection K B j (dot g v) x (dot g (fun i => u i-v i))).symm

theorem digit_compression (g v : ι → ℤ) (hv : error v R)
    (hm : 4*(Fintype.card ι+1)*R ≤ m) (ht : 2*r ≤ T) (ht' : T ≤ 4*r)
    (he : r+j = K+1) (hh : h = j*B + dot g v) :
    16 * ((choices ι m T).image (project K B h g)).card ≤ 13*(choices ι m T).card := by
  have hr : R ≤ m := by nlinarith
  let C := choices ι m T
  let D := discard r m R v
  let f := project K B h g
  have hs : C.image f ⊆ (C \ D).image f := by
    apply image_subset_iff.mpr
    intro p hp
    by_cases hd : p ∈ D
    · exact mem_image.mpr (reflected g v hv hr ht he hh p hd)
    · exact mem_image.mpr ⟨p,mem_sdiff.mpr ⟨hp,hd⟩,rfl⟩
  have hd : D ⊆ C := discard_sub hv hr (by omega)
  have hsz := (card_le_card hs).trans card_image_le
  rw [card_sdiff_of_subset hd] at hsz
  have hc : 3*C.card ≤ 16*D.card := by
    unfold C D
    rw [choices_card,discard_card]
    calc
      _ = T * (3 * (2*m+1)^Fintype.card ι) := by ring
      _ ≤ (4*r) * (4*(2*(m-R)+1)^Fintype.card ι) :=
        Nat.mul_le_mul ht' (overlap m R _ hm)
      _ = _ := by ring
  change 16*(C.image f).card ≤ 13*C.card
  omega
end
end E257.Box
end

/- Places257 -/
section
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {K j m R r : ℕ} {B h : ℤ}

def copies (K : ℕ) := 100 * Nat.clog 2 (K+1)
def levels (K : ℕ) := Nat.clog 2 (2*K+1)
abbrev Place (K : ℕ) := Fin (copies K) × Fin (levels K)
def places (K : ℕ) := copies K * levels K
def height (i : Fin (levels K)) := 2^(i.val+1)
def strings (ι : Type*) [Fintype ι] (K m : ℕ) : Finset (Place K → Digit ι) :=
  Fintype.piFinset fun p => choices ι m (height p.2)

theorem mem_strings {s : Place K → Digit ι} :
    s ∈ strings ι K m ↔ ∀ i : Place K, s i ∈ choices ι m (height i.2) :=
  Fintype.mem_piFinset

theorem count_places (K : ℕ) : Fintype.card (Place K) = places K := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; rfl

theorem height_bounds (i : Fin (levels K)) :
    2 ≤ height i ∧ height i ≤ 4*K+2 := by
  have h1 : 0 < levels K := Nat.zero_lt_of_lt i.isLt
  have hk : 1 < 2*K+1 := by
    by_contra! h
    rw [levels,Nat.clog_of_right_le_one h] at h1; omega
  have h := Nat.pow_pred_clog_lt_self 2 hk
  unfold height
  refine ⟨Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ i.val+1 by omega),?_⟩
  have hi : i.val ≤ (levels K).pred := by rw [Nat.pred_eq_sub_one]; omega
  have h2 := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi).trans h.le
  rw [pow_succ]; omega

theorem matching (hr : 0 < r) (hr' : r ≤ K) :
    ∃ i : Fin (levels K), 2*r ≤ height i ∧ height i ≤ 4*r := by
  have hr1 : 1 < 2*r+1 := by omega
  have hi := Nat.clog_pos (by decide : 1 < (2:ℕ)) hr1
  have hi' : Nat.clog 2 (2*r+1) ≤ levels K := Nat.clog_mono_right _ (by omega)
  refine ⟨⟨(Nat.clog 2 (2*r+1)).pred,by rw [Nat.pred_eq_sub_one]; omega⟩,?_⟩
  have h1 := Nat.le_pow_clog (by decide : 1 < (2:ℕ)) (2*r+1)
  have h2 := Nat.pow_pred_clog_lt_self 2 hr1
  unfold height
  dsimp only
  constructor
  · rw [Nat.pred_eq_sub_one,Nat.sub_add_cancel hi]
    omega
  · rw [pow_succ]; omega

theorem strings_count (ι : Type*) [Fintype ι] (K m : ℕ) :
    2^places K ≤ (strings ι K m).card ∧
    (strings ι K m).card ≤ ((4*K+2)*(2*m+1)^Fintype.card ι)^places K := by
  rw [strings,Fintype.card_piFinset,← count_places,← card_univ,← prod_const,← prod_const]
  constructor
  · apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro i _
    rw [choices_card]
    exact (height_bounds i.2).1.trans (Nat.le_mul_of_pos_right _ (by positivity))
  · apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro i _
    rw [choices_card]
    exact Nat.mul_le_mul_right _ (height_bounds i.2).2

theorem saving (K : ℕ) : (K+1)^8 * 13^copies K ≤ 16^copies K := by
  have h1 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < (2:ℕ)) (K+1)) 8
  rw [← pow_mul,mul_comm (Nat.clog _ _),pow_mul] at h1
  refine (Nat.mul_le_mul_right _ h1).trans ?_
  rw [copies,pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by norm_num) _

theorem prod_scale (i : Fin (levels K)) (a : ℕ) :
    (∏ p : Place K, if p.2 = i then a else 1) = a^copies K := by
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_ite_eq' i (fun _ => a),prod_const,card_univ,Fintype.card_fin]
end
end E257.Box
end

/- Compress257 -/
section
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {K j m R : ℕ} {B h : ℤ}

def outputs (K m : ℕ) (B h : ℤ) (g : ι → ℤ) : Finset (Place K → ℤ) :=
  Fintype.piFinset fun p => (choices ι m (height p.2)).image (project K B h g)

theorem outputs_count (g v : ι → ℤ) (hv : error v R)
    (hm : 4*(Fintype.card ι+1)*R ≤ m) (hj : 1 ≤ j) (hj' : j ≤ K)
    (hh : h = j*B + dot g v) :
    (K+1)^8 * (outputs K m B h g).card ≤ (strings ι K m).card := by
  let r := K+1-j
  have he : r+j = K+1 := by unfold r; omega
  obtain ⟨i,ht,ht'⟩ := matching (show 0 < r by omega) (show r ≤ K by omega)
  let C (p : Place K) := choices ι m (height p.2)
  let f := project K B h g
  have h1 (p : Place K) (_ : p ∈ univ) :
      (if p.2 = i then 16 else 1)*((C p).image f).card ≤
      (if p.2 = i then 13 else 1)*(C p).card := by
    split
    · rename_i hpi
      unfold C
      rw [hpi]
      exact digit_compression g v hv hm ht ht' he hh
    · simpa only [one_mul] using
        Nat.mul_le_mul_left 1 (card_image_le (s:=C p) (f:=f))
  have h2 := prod_le_prod₀ (fun _ _ => Nat.zero_le _) h1
  rw [prod_mul_distrib,prod_mul_distrib,prod_scale,prod_scale] at h2
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 13^copies K by positivity)
  rw [outputs,strings,Fintype.card_piFinset,Fintype.card_piFinset,← mul_assoc,mul_comm
    (13^copies K) ((K+1)^8)]
  exact (Nat.mul_le_mul_right _ (saving K)).trans h2

/-- Compression is stable under arbitrary further processing of the projected digits. -/
theorem early {α : Type*} [DecidableEq α] (g v : ι → ℤ) (hv : error v R)
    (hm : 4*(Fintype.card ι+1)*R ≤ m) (hj : 1 ≤ j) (hj' : j ≤ K)
    (hh : h = j*B + dot g v)
    (f : (Place K → Digit ι) → α) (F : (Place K → ℤ) → α)
    (hf : ∀ s ∈ strings ι K m, f s = F (fun p => project K B h g (s p))) :
    (K+1)^8 * ((strings ι K m).image f).card ≤ (strings ι K m).card := by
  have hs : (strings ι K m).image f ⊆ (outputs K m B h g).image F := by
    apply image_subset_iff.mpr
    intro s hs
    exact mem_image.mpr ⟨_,Fintype.mem_piFinset.mpr
      (fun p => mem_image_of_mem _ (mem_strings.mp hs p)),(hf s hs).symm⟩
  exact (Nat.mul_le_mul_left _ ((card_le_card hs).trans card_image_le)).trans
    (outputs_count g v hv hm hj hj' hh)
end
end E257.Box
end

/- RadixGap257 -/
section
namespace E257.Box
open Finset
open scoped Classical
noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ] {Q r Λ D : ℤ}

theorem radix_fin (hq : 1 < Q) (_hr : 0 < r) (n : ℕ) (c : Fin n → ℤ)
    (hc : ∀ i, |c i| ≤ (Q-1)*r)
    (hc' : ∀ i, c i ≠ 0 → r ≤ |c i|) :
    let v := ∑ i, Q^i.val*c i
    |v| ≤ (Q^n-1)*r ∧ ((∃ i, c i ≠ 0) → r ≤ |v|) := by
  induction n with
  | zero => simp
  | succ n ih =>
    dsimp only
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    let f (i : Fin n) := c i.castSucc
    let v := ∑ i, Q^i.val*f i
    let a := c (Fin.last n)
    obtain ⟨h₁,h₂⟩ := ih f (fun i => hc i.castSucc) (fun i => hc' i.castSucc)
    have hq' : 0 < Q := by omega
    change |v+Q^n*a| ≤ _ ∧ (_ → r ≤ |v+Q^n*a|)
    constructor
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_pos (by positivity : 0 < Q^n),pow_succ]
      have hu : Q^n*|a| ≤ Q^n*((Q-1)*r) :=
        mul_le_mul_of_nonneg_left (hc _) (by positivity)
      change |v| ≤ _ at h₁
      linarith
    · intro hex
      by_cases ha : a = 0
      · rw [ha,mul_zero,add_zero]
        apply h₂
        obtain ⟨i,hi⟩ := hex
        refine Fin.lastCases (motive:=fun i => c i ≠ 0 → ∃ k, f k ≠ 0)
          (fun h => (h ha).elim) (fun k hk => ⟨k,hk⟩) i hi
      · rw [add_comm]
        refine le_trans ?_ (abs_sub_abs_le_abs_add _ _)
        rw [abs_mul,abs_of_pos (by positivity : 0 < Q^n)]
        have hl : Q^n*r ≤ Q^n*|a| := mul_le_mul_of_nonneg_left (hc' _ ha) (by positivity)
        change |v| ≤ _ at h₁
        linarith

def pos (i : σ) := (Fintype.equivFin σ i).val

theorem radix (hq : 1 < Q) (hr : 0 < r) (c : σ → ℤ)
    (hc : ∀ i, |c i| ≤ (Q-1)*r)
    (hc' : ∀ i, c i ≠ 0 → r ≤ |c i|) :
    let v := ∑ i, Q^(pos i)*c i
    |v| ≤ Q^(Fintype.card σ)*r ∧ ((∃ i, c i ≠ 0) → r ≤ |v|) := by
  let e := Fintype.equivFin σ
  let f i := c (e.symm i)
  have he : ∑ i, Q^(pos i)*c i = ∑ i, Q^i.val*f i :=
    Fintype.sum_equiv e _ _ fun i => by simp [pos,f,e]
  dsimp only
  rw [he]
  obtain ⟨h₁,h₂⟩ := radix_fin hq hr _ f (fun i => hc _) (fun i => hc' _)
  refine ⟨by linarith,?_⟩
  rintro ⟨i,hi⟩
  exact h₂ ⟨e i,by simpa [f] using hi⟩

structure Spread (g : ι → ℤ) (Λ : ℤ) : Prop where
  pos : ∀ i, 0 < g i
  gap : ∀ i j, i ≠ j → g i ≤ g j → Λ*g i ≤ g j

theorem Spread.nonzero {g : ι → ℤ} (h : Spread g Λ) (c : ι → ℤ)
    (hD : 0 < D) (hr : 0 < r) (hΛ : Fintype.card ι * D < Λ)
    (hc : ∀ i, |c i| ≤ D*r) (hl : ∀ i, c i ≠ 0 → r ≤ |c i|)
    (hs : ∃ i, c i ≠ 0) : ∑ i, g i*c i ≠ 0 := by
  let S := univ.filter (fun i => c i ≠ 0)
  obtain ⟨k,hk,hmax⟩ := exists_max_image S g (by
    obtain ⟨i,hi⟩ := hs
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  have hk' := h.pos k
  have h0 : 0 < Λ := lt_of_le_of_lt (by positivity) hΛ
  let E := univ.erase k
  have hb : Λ * |∑ i ∈ E, g i*c i| < Λ * (g k*r) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) h0.le) ?_
    rw [mul_sum]
    refine lt_of_le_of_lt (sum_le_card_nsmul _ _ (g k*(D*r)) ?_) ?_
    · intro i hi
      by_cases he : c i = 0
      · rw [he,mul_zero,abs_zero,mul_zero]
        positivity
      rw [abs_mul,abs_of_pos (h.pos i),← mul_assoc]
      exact mul_le_mul (h.gap i k (mem_erase.mp hi).1
        (hmax i (mem_filter.mpr ⟨mem_univ _,he⟩))) (hc i) (abs_nonneg _) hk'.le
    · rw [nsmul_eq_mul]
      have he : (E.card:ℤ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ _
      have hh := (mul_le_mul_of_nonneg_right he hD.le).trans_lt hΛ
      linarith [mul_lt_mul_of_pos_right hh (by positivity : 0 < g k*r)]
  have ha := lt_of_mul_lt_mul_left hb h0.le
  have hh := hl k (mem_filter.mp hk).2
  rw [← sum_erase_add _ _ (mem_univ k)]
  intro hz
  have h1 : (∑ i ∈ E, g i*c i) = -(g k*c k) := eq_neg_of_add_eq_zero_left hz
  rw [h1,abs_neg,abs_mul,abs_of_pos hk'] at ha
  exact ha.not_ge (mul_le_mul_of_nonneg_left hh hk'.le)
end
end E257.Box
end

/- Weighted257 -/
section
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {ι σ : Type*} [Fintype ι] [Fintype σ] {Q r Λ D M B : ℤ} {g : ι → ℤ}

theorem weighted (h : Spread g Λ) (hq : 1 < Q)
    (hΛ : Fintype.card ι * Q^Fintype.card σ < Λ) (hr : 0 < r)
    (x : σ → ι → ℤ) (hx : ∃ p i, x p i ≠ 0) (hd : ∀ p i, |x p i| ≤ D)
    (w : σ → ℤ) (hw : ∀ p, r ≤ w p ∧ w p ≤ M*r) (hm : D*M ≤ Q-1) :
    ∑ p, Q^pos p * (dot g (x p)*w p) ≠ 0 := by
  let c (i : ι) (p : σ) := x p i*w p
  let v (i : ι) := ∑ p, Q^pos p * c i p
  have hq' : 0 < Q := by omega
  have h1 (i : ι) : |v i| ≤ Q^Fintype.card σ*r ∧
      ((∃ p, c i p ≠ 0) → r ≤ |v i|) := by
    apply radix hq hr
    · intro p
      have hp := (hw p).1
      rw [show c i p = x p i*w p from rfl,abs_mul,abs_of_pos (hr.trans_le hp)]
      calc
        _ ≤ D*(M*r) := mul_le_mul (hd p i) (hw p).2 (by omega) ((abs_nonneg _).trans (hd p i))
        _ ≤ (Q-1)*r := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hm hr.le
    · intro p hp
      have hp' := left_ne_zero_of_mul hp
      change x p i ≠ 0 at hp'
      unfold c
      rw [abs_mul,abs_of_pos (hr.trans_le (hw p).1)]
      exact (hw p).1.trans (le_mul_of_one_le_left (hr.trans_le (hw p).1).le (Int.one_le_abs hp'))
  have he : ∑ p, Q^pos p * (dot g (x p)*w p) = ∑ i, g i*v i := by
    unfold dot v c
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun p _ => by ring
  rw [he]
  apply h.nonzero v (by positivity) hr hΛ (fun i => (h1 i).1)
  · intro i hi
    apply (h1 i).2
    by_contra! hn
    exact hi (sum_eq_zero fun p _ => by rw [hn p,mul_zero])
  · obtain ⟨p,i,hx⟩ := hx
    have h2 := (h1 i).2 ⟨p,mul_ne_zero hx (hr.trans_le (hw p).1).ne'⟩
    exact ⟨i,abs_pos.mp (hr.trans_le h2)⟩

def extra (B : ℤ) (g : ι → ℤ) : Option ι → ℤ
  | none => B
  | some i => g i

def coeff (d : Digit ι) := extra d.1 d.2

theorem eval_difference (B : ℤ) (g : ι → ℤ) (x y : Digit ι) :
    dot (extra B g) (fun i => coeff x i - coeff y i) = z B g x - z B g y := by
  rw [dot,Fintype.sum_option]
  simp only [coeff,extra,z,dot,mul_sub,sum_sub_distrib]
  ring

theorem diff_ne {s t : σ → Digit ι} (hne : s ≠ t) :
    ∃ p i, coeff (s p) i - coeff (t p) i ≠ 0 := by
  by_contra! hx
  apply hne
  funext p
  exact Prod.ext (sub_eq_zero.mp (hx p none)) (funext fun i => sub_eq_zero.mp (hx p (some i)))

structure Basis (g : ι → ℤ) (B Λ : ℤ)  : Prop extends Spread (extra B g) Λ where
  lower : ∀ i, Λ * g i ≤ B

omit [Fintype ι] in
theorem Basis.low (h : Basis g B Λ) (i : ι) : 0 < g i := h.pos (some i)
omit [Fintype ι] in
theorem Basis.high (h : Basis g B Λ) : 0 < B := h.pos none

theorem Basis.tiny (h : Basis g B Λ) (hl : 0 < Λ) {m : ℕ} (v : ι → ℤ)
    (hv : error v m) (hs : 8*Fintype.card ι*(m:ℤ) ≤ Λ) :
    8*|dot g v| ≤ B := by
  have hb := h.high
  apply le_of_mul_le_mul_left _ hl
  rw [mul_left_comm]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hl.le) (by norm_num)) ?_
  rw [mul_sum]
  have hu : ∑ i, Λ * |g i*v i| ≤ ∑ _i : ι, B * (m:ℤ) := by
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_of_pos (h.low i),← mul_assoc]
    exact mul_le_mul (h.lower i) (hv i) (abs_nonneg _) hb.le
  rw [sum_const,card_univ,nsmul_eq_mul] at hu
  linarith [mul_le_mul_of_nonneg_right hs hb.le]
end
end E257.Box
end

/- DigitStage257 -/
section
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {K j m R : ℕ} {B Λ h : ℤ} {g : ι → ℤ}

abbrev StringAt (ι : Type*) (K : ℕ) := Place K → Digit ι
def Q (K m : ℕ) := 1000*(K+1)^2*(m+1)
def U (K m : ℕ) (B : ℤ) (g : ι → ℤ) (s : StringAt ι K) :=
  2*∑ p, (Q K m:ℤ)^pos p*z B g (s p)
def V (K m : ℕ) (B : ℤ) (g : ι → ℤ) (s : StringAt ι K) :=
  ∑ p, (Q K m:ℤ)^pos p*((2*(K:ℤ)+3)*B*z B g (s p)-z B g (s p)^2)
def proj (K m : ℕ) (B h : ℤ) (g : ι → ℤ) (s : StringAt ι K) :=
  h*U K m B g s - V K m B g s

theorem proj_eq (K m : ℕ) (B h : ℤ) (g : ι → ℤ) (s : StringAt ι K) :
    proj K m B h g s = ∑ p, (Q K m:ℤ)^pos p * project K B h g (s p) := by
  unfold proj U V project Stage.digit
  rw [← mul_assoc,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem early_bound (g v : ι → ℤ) (hv : error v R)
    (hm : 4*(Fintype.card ι+1)*R ≤ m) (hj : 1 ≤ j) (hj' : j ≤ K)
    (hh : h = j*B + dot g v) (α Δ : ℤ) :
    (K+1)^8 * ((strings ι K m).image
      (fun s => α*h + Δ*proj K m B h g s)).card ≤ (strings ι K m).card := by
  refine early g v hv hm hj hj' hh _
    (fun u => α*h + Δ*∑ p, (Q K m:ℤ)^pos p * u p) ?_
  intro s _
  rw [proj_eq]

theorem Q_lb (K m : ℕ) : 1 < (Q K m:ℤ) ∧
    4*((K:ℤ)+1)*(m+1)*(32*(K+1)) ≤ (Q K m:ℤ)-1 := by
  unfold Q
  push_cast
  have h1 : 1 ≤ ((K:ℤ)+1)^2*(m+1) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by omega)) (by omega)
  constructor <;> linarith

theorem digits {s : StringAt ι K} (hs : s ∈ strings ι K m) (p : Place K) :
    1 ≤ (s p).1 ∧ (s p).1 ≤ 4*(K:ℤ)+2 ∧ error (s p).2 m := by
  obtain ⟨hx,hv⟩ := mem_product.mp (mem_strings.mp hs p)
  obtain ⟨h1,h2⟩ := mem_Icc.mp hx
  exact ⟨h1,h2.trans (by exact_mod_cast (height_bounds p.2).2),cube_iff.mp hv⟩

theorem digits_diff {s t : StringAt ι K} (hs : s ∈ strings ι K m) (ht : t ∈ strings ι K m)
    (p : Place K) (i : Option ι) :
    |coeff (s p) i - coeff (t p) i| ≤ 4*((K:ℤ)+1)*(m+1) := by
  obtain ⟨hs1,hs2,hs3⟩ := digits hs p
  obtain ⟨ht1,ht2,ht3⟩ := digits ht p
  cases i with
  | none =>
    change |(s p).1-(t p).1| ≤ _
    rw [abs_le]
    constructor <;> nlinarith
  | some i =>
    change |(s p).2 i-(t p).2 i| ≤ _
    have h1 := abs_le.mp (hs3 i)
    have h2 := abs_le.mp (ht3 i)
    rw [abs_le]
    constructor <;> nlinarith

def Gap (ι : Type*) [Fintype ι] (K m : ℕ) (Λ : ℤ) :=
  ((Fintype.card ι:ℤ)+1)*(Q K m:ℤ)^places K < Λ ∧ 8*Fintype.card ι*(m:ℤ) ≤ Λ

theorem compare_strings (hb : Basis g B Λ) (hgap : Gap ι K m Λ)
    {s t : StringAt ι K} (hs : s ∈ strings ι K m) (ht : t ∈ strings ι K m) (hne : s ≠ t)
    (w : Place K → ℤ) {r : ℤ} (hr : 0 < r)
    (hw : ∀ p, r ≤ w p ∧ w p ≤ 32*((K:ℤ)+1)*r) :
    ∑ p, (Q K m:ℤ)^pos p * ((z B g (s p)-z B g (t p))*w p) ≠ 0 := by
  have h := weighted hb.toSpread (Q_lb K m).1 (by
    rw [Fintype.card_option,Nat.cast_add,Nat.cast_one,count_places]
    exact hgap.1) hr _ (diff_ne hne) (digits_diff hs ht) w hw (Q_lb K m).2
  simp_rw [eval_difference] at h
  exact h

theorem distinct_U (hb : Basis g B Λ) (hgap : Gap ι K m Λ) :
    Set.InjOn (U K m B g) (strings ι K m) := by
  intro s hs t ht he
  by_contra hne
  have h := compare_strings hb hgap hs ht hne (fun _ => 1) (r:=1) (by decide)
    (by intro p; constructor <;> omega)
  simp only [mul_one,mul_sub,sum_sub_distrib] at h
  unfold U at he
  exact h (by linarith)
end
end E257.Box
end

/- Retained257 -/
section
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {K j m R : ℕ} {B Λ h : ℤ} {g : ι → ℤ}

def multiplier (K : ℕ) (B h x y : ℤ) :=
  2*(2*h-(2*(K:ℤ)+3)*B+x+y)

theorem retained_weights (hk : 1 ≤ K) (hj : K+1 ≤ j)
    (hb : Basis g B Λ) (hgap : Gap ι K m Λ) (hh : 8*|h-j*B| ≤ B)
    {s t : StringAt ι K} (hs : s ∈ strings ι K m) (ht : t ∈ strings ι K m)
    (p : Place K) :
    let r := (2*((j:ℤ)-(K+1))+1)*B
    let w := multiplier K B h (z B g (s p)) (z B g (t p))
    r ≤ w ∧ w ≤ 32*((K:ℤ)+1)*r := by
  obtain ⟨hs1,hs2,hs3⟩ := digits hs p
  obtain ⟨ht1,ht2,ht3⟩ := digits ht p
  have hl : 0 < Λ := lt_of_le_of_lt (by positivity) hgap.1
  have h1 := hb.tiny hl _ hs3 hgap.2
  have h2 := hb.tiny hl _ ht3 hgap.2
  have hb' := hb.high
  have h3 := SmallRadix.weight (K:=(K:ℤ)) (j:=(j:ℤ)) (by omega) (by omega)
    hs1 ht1 hs2 ht2
  have h4 := mul_le_mul_of_nonneg_right h3.1 hb'.le
  have h5 := mul_le_mul_of_nonneg_right h3.2 hb'.le
  have h6 : B ≤ (2*((j:ℤ)-(K+1))+1)*B :=
    le_mul_of_one_le_left hb'.le (by omega)
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ (K:ℤ)+1 by omega)
  have h8 : B ≤ ((K:ℤ)+1)*B := le_mul_of_one_le_left hb'.le (by omega)
  have h9 := abs_le.mp (show |h-j*B| ≤ |h-j*B| from le_rfl)
  have h10 := abs_le.mp (show |dot g (s p).2| ≤ |dot g (s p).2| from le_rfl)
  have h11 := abs_le.mp (show |dot g (t p).2| ≤ |dot g (t p).2| from le_rfl)
  dsimp only [multiplier,z]
  constructor <;> linarith

theorem retained (hk : 1 ≤ K) (hj : K+1 ≤ j)
    (hb : Basis g B Λ) (hgap : Gap ι K m Λ) (hh : 8*|h-j*B| ≤ B) :
    Set.InjOn (proj K m B h g) (strings ι K m) := by
  intro s hs t ht he
  by_contra hne
  let w := fun p => multiplier K B h (z B g (s p)) (z B g (t p))
  have hr : 0 < (2*((j:ℤ)-(K+1))+1)*B := mul_pos (by omega) hb.high
  apply compare_strings hb hgap hs ht hne w hr (retained_weights hk hj hb hgap hh hs ht)
  have h1 : 2*(proj K m B h g s - proj K m B h g t) = 0 := by rw [he,sub_self,mul_zero]
  rw [proj_eq,proj_eq,← sum_sub_distrib,mul_sum] at h1
  refine Eq.trans ?_ h1
  apply sum_congr rfl
  intro p _
  dsimp only [w,multiplier,project,Stage.digit]
  ring

theorem retained_output (hk : 1 ≤ K) (hj : K+1 ≤ j)
    (hb : Basis g B Λ) (hgap : Gap ι K m Λ) (hh : 8*|h-j*B| ≤ B)
    (α : ℤ) {Δ : ℤ} (hΔ : Δ ≠ 0) :
    Set.InjOn (fun s => α*h + Δ*proj K m B h g s) (strings ι K m) := by
  intro s hs t ht he
  exact retained hk hj hb hgap hh hs ht (mul_left_cancel₀ hΔ (add_left_cancel he))
end
end E257.Box
end

/- SymbolStep257 -/
section
namespace E257.Box
open Finset Branch SmallRadix
open scoped Classical
noncomputable section
variable {k s Λ A A' α Δ B : ℕ} {S : Finset ℕ}

def advance (S : Finset ℕ) (B α Δ : ℕ) :=
  S.image (fun x => α*x) ∪ ((insert B S) ×ˢ (insert B S)).image (fun p => Δ*(p.1*p.2))

def seen (a d : ℕ → ℕ) (k : ℕ) := (mono 1 k).image (value a d k)

theorem stable_value {a d a' d' : ℕ → ℕ} (ha : ∀ i < k, a' i = a i)
    (hd : ∀ i < k, d' i = d i) (w : Word) : value a' d' k w = value a d k w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rcases w with _|⟨⟨x,y,z⟩,t⟩
    · rfl
    rw [value,value,ha k (by omega),hd k (by omega),
      ih (fun i hi => ha i (by omega)) (fun i hi => hd i (by omega))]

theorem next_seen {a d : ℕ → ℕ} (h : insert B S ⊆ seen a d k) :
    insert (a k*B) (advance S B (a k) (d k)) ⊆ seen a d (k+1) := by
  have hl (x) (hx : x ∈ insert B S) : a k*x ∈ seen a d (k+1) := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (h hx)
    refine mem_image.mpr ⟨(1,0,0)::u,?_,by simp [value]⟩
    rw [mono]
    exact mem_union_left _ (mem_image.mpr ⟨u,hu,rfl⟩)
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact hl _ (mem_insert_self _ _)
  rcases mem_union.mp hx with h1|h2
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h1
    exact hl _ (mem_insert_of_mem hy)
  obtain ⟨⟨y,z⟩,hyz,rfl⟩ := mem_image.mp h2
  obtain ⟨hy,hz⟩ := mem_product.mp hyz
  change y ∈ _ at hy
  change z ∈ _ at hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (h hy)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (h hz)
  refine mem_image.mpr ⟨(0,1,0)::times u v,?_,?_⟩
  · rw [mono]
    exact mem_union_right _ (mem_image.mpr ⟨(0,u,v),mem_product.mpr
      ⟨mem_range.mpr (by simp),mem_product.mpr ⟨hu,hv⟩⟩,rfl⟩)
  · simp only [value,pow_zero,pow_one,one_mul,
      evaluate_product (encode _ _ hu) (encode _ _ hv)]

structure History (a d b : ℕ → ℕ) (s Λ k A : ℕ) : Prop where
  positive : 1 < Λ
  size : ∀ i < k, 1 ≤ b i
  alpha : ∀ i < k, 1 ≤ a i ∧ a i ≤ A
  delta : ∀ i < k, 1 ≤ d i ∧ d i ≤ A
  gap : ∀ i < k, d i * (Λ * b i^(2^(s+1))) ≤ a i
  old : ∀ i < k, ∀ j < i, 1 ≤ a j ∧ a j ≤ b i ∧ 1 ≤ d j ∧ d j ≤ b i

variable {a d b : ℕ → ℕ}
theorem History.spacing (h : History a d b s Λ k A) (hk : k ≤ s) :
    Spaced a d b k Λ := by
  refine ⟨h.positive.le,h.size,fun i hi => (h.delta i hi).1,?_,h.old⟩
  intro i hi
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)) (h.gap i hi)
  exact Nat.pow_le_pow_right (h.size i hi)
    (Nat.pow_le_pow_right (by decide) (by omega))

def extend (a : ℕ → ℕ) (k α i : ℕ) := if i < k then a i else α

theorem History.append (h : History a d b s Λ k A)
    (hA : 1 ≤ A) (hA' : A ≤ A') (ha : 1 ≤ α) (ha' : α ≤ A')
    (hd : 1 ≤ Δ) (hd' : Δ ≤ A') (ht : Δ * (Λ * A^(2^(s+1))) ≤ α) :
    History (extend a k α) (extend d k Δ) (extend b k A) s Λ (k+1) A' := by
  refine ⟨h.positive,?_,?_,?_,?_,?_⟩
  · intro i hi
    by_cases he : i < k
    · simpa [extend,he] using h.size i he
    · simpa [extend,he] using hA
  · intro i _
    unfold extend
    split
    · rename_i he; exact ⟨(h.alpha i he).1,(h.alpha i he).2.trans hA'⟩
    exact ⟨ha,ha'⟩
  · intro i _
    unfold extend
    split
    · rename_i he; exact ⟨(h.delta i he).1,(h.delta i he).2.trans hA'⟩
    exact ⟨hd,hd'⟩
  · intro i _
    by_cases he : i < k
    · simpa [extend,he] using h.gap i he
    · simpa [extend,he] using ht
  · intro i hi j hj
    have hj' : j < k := by omega
    by_cases he : i < k
    · simpa [extend,he,hj'] using h.old i he j hj
    · simp only [extend,if_pos hj',if_neg he]
      exact ⟨(h.alpha j hj').1,(h.alpha j hj').2,h.delta j hj'⟩
end
end E257.Box
end

/- Frame257 -/
section
namespace E257.Box
open Finset Branch SmallRadix
open scoped Classical
noncomputable section
variable {k s Λ A A' α Δ B W : ℕ} {S : Finset ℕ}

structure Frame (s Λ k A B : ℕ) (S : Finset ℕ) : Prop where
  positive : 1 ≤ B
  max : B ≤ A
  lesser : ∀ x ∈ S, 0 < x ∧ x < B
  codes : ∃ a d b, History a d b s Λ k A ∧ insert B S ⊆ seen a d k

theorem first_frame (hl : 1 < Λ) (ha : 1 ≤ A) (s : ℕ) : Frame s Λ 0 A 1 ∅ := by
  refine ⟨le_rfl,ha,by simp,fun _ => 0,fun _ => 0,fun _ => 0,?_,?_⟩
  · exact ⟨hl,by simp,by simp,by simp,by simp,by simp⟩
  · simp [seen,mono,value]

theorem Frame.next (h : Frame s Λ k A B S) (hA : A ≤ A') (hd : 1 ≤ Δ) (hd' : Δ ≤ A')
    (ht : Δ*(Λ*A^(2^(s+1))) ≤ α) (hb : α*B ≤ A') :
    Frame s Λ (k+1) A' (α*B) (advance S B α Δ) := by
  obtain ⟨a,d,b,hist,hs⟩ := h.codes
  have ha : 1 ≤ A := h.positive.trans h.max
  have hB : 0 < B := h.positive
  have hlt : Δ*B < α := by
    have hle : B ≤ A^(2^(s+1)) :=
      h.max.trans (Nat.le_self_pow (by positivity) _)
    have hlt : B < Λ*A^(2^(s+1)) :=
      hle.trans_lt (by nlinarith [hist.positive])
    exact (Nat.mul_lt_mul_of_pos_left hlt hd).trans_le ht
  have hp : 1 ≤ α := lt_of_le_of_lt (Nat.zero_le _) hlt
  have ha' : α ≤ A' := (Nat.le_mul_of_pos_right _ hB).trans hb
  refine ⟨Nat.mul_pos hp hB,hb,?_,extend a k α,extend d k Δ,extend b k A,
    hist.append ha hA hp ha' hd hd' ht,?_⟩
  · intro x hx
    rcases mem_union.mp hx with h1|h2
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h1
      exact ⟨Nat.mul_pos hp (h.lesser y hy).1,Nat.mul_lt_mul_of_pos_left (h.lesser y hy).2 hp⟩
    obtain ⟨⟨y,z⟩,hyz,rfl⟩ := mem_image.mp h2
    have le (u : ℕ) (hu : u ∈ insert B S) : 0 < u ∧ u ≤ B := by
      rcases mem_insert.mp hu with rfl|hu
      · exact ⟨hB,le_rfl⟩
      · exact ⟨(h.lesser u hu).1,(h.lesser u hu).2.le⟩
    obtain ⟨hy,hz⟩ := mem_product.mp hyz
    obtain ⟨hy1,hy2⟩ := le y hy
    obtain ⟨hz1,hz2⟩ := le z hz
    refine ⟨Nat.mul_pos hd (Nat.mul_pos hy1 hz1),?_⟩
    have h2 := Nat.mul_lt_mul_of_pos_right hlt hB
    rw [mul_assoc] at h2
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hy2 hz2)).trans_lt h2
  · have hh : insert B S ⊆ seen (extend a k α) (extend d k Δ) k := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp (hs hx)
      exact mem_image.mpr ⟨u,hu,stable_value (fun i hi => if_pos hi) (fun i hi => if_pos hi) u⟩
    simpa only [show extend a k α k = α by simp [extend],
      show extend d k Δ k = Δ by simp [extend]] using next_seen hh

def gen (S : Finset ℕ) (i : ↥S) : ℤ := i.val

theorem Frame.count (h : Frame s Λ k A B S) :
    Fintype.card ↥S+1 ≤ (mono 1 k).card := by
  obtain ⟨a,d,_,_,hs⟩ := h.codes
  have hb : B ∉ S := fun hB => (h.lesser B hB).2.false
  have h1 := card_le_card hs
  rw [card_insert_of_notMem hb] at h1
  rw [Fintype.card_coe]
  exact h1.trans card_image_le

theorem Frame.basis (h : Frame s Λ k A B S) (hk : k ≤ s) :
    Basis (gen S) B Λ := by
  obtain ⟨a,d,b,hist,hs⟩ := h.codes
  let f : Option ↥S → ℕ := fun i => i.elim B Subtype.val
  have hpos : ∀ i, 0 < f i := by
    rintro (_|i)
    · exact h.positive
    exact (h.lesser _ i.property).1
  have hmem : ∀ i, f i ∈ seen a d k := by
    rintro (_|i)
    · exact hs (mem_insert_self _ _)
    exact hs (mem_insert_of_mem i.property)
  have hinj : Function.Injective f := by
    rintro (_|i) (_|j) he
    · rfl
    · exact ((h.lesser _ j.property).2.ne he.symm).elim
    · exact ((h.lesser _ i.property).2.ne he).elim
    · exact congrArg some (Subtype.ext he)
  have he (i) : extra (B:ℤ) (gen S) i = ↑(f i) := by cases i <;> rfl
  have gap (i j) (hne : i ≠ j) (hle : f i ≤ f j) : Λ*f i ≤ f j := by
    obtain ⟨u,hu,hu'⟩ := mem_image.mp (hmem i)
    obtain ⟨v,hv,hv'⟩ := mem_image.mp (hmem j)
    have huv : u ≠ v := fun e => hne (hinj (hu'.symm.trans ((congrArg _ e).trans hv')))
    have hg := single_gap (hist.spacing hk) le_rfl hu hv huv
    rw [hu',hv'] at hg
    exact hg.resolve_right (by nlinarith [hpos j,hist.positive])
  refine ⟨⟨fun i => ?_,fun i j hne hle => ?_⟩,fun i => ?_⟩
  · rw [he]; exact_mod_cast hpos i
  · rw [he,he] at hle ⊢
    exact_mod_cast gap i j hne (by exact_mod_cast hle)
  · unfold gen
    have h1 : Λ*i.val ≤ B := gap (some i) none (by simp) (h.lesser _ i.property).2.le
    exact_mod_cast h1
end
end E257.Box
end

/- LinearBox257 -/
section
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {S : Finset ℕ} {x y : ℤ} {m n B R α Δ : ℕ}

def Fits (S : Finset ℕ) (x : ℤ) (R : ℕ) := ∃ v : ↥S → ℤ, error v R ∧ x = dot (gen S) v

theorem Fits.mono (h : Fits S x m) (hm : m ≤ n) : Fits S x n := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨v,fun i => (hv i).trans (by exact_mod_cast hm),he⟩

theorem Fits.basis (hb : B ∈ S) (hx : |x| ≤ (R:ℤ)) : Fits S (B*x) R := by
  let b : ↥S := ⟨B,hb⟩
  refine ⟨fun i => if b = i then x else 0,?_,?_⟩
  · intro i
    dsimp only
    split
    · exact hx
    · simp
  · simp [dot,mul_ite,gen,b]

theorem Fits.add (h : Fits S x m) (h' : Fits S y n) : Fits S (x+y) (m+n) := by
  obtain ⟨v,hv,rfl⟩ := h
  obtain ⟨w,hw,rfl⟩ := h'
  refine ⟨fun i => v i+w i,fun i => ?_,?_⟩
  · rw [Nat.cast_add]; exact (abs_add_le _ _).trans (add_le_add (hv i) (hw i))
  · simp only [dot,mul_add,sum_add_distrib]

theorem Fits.scale (h : Fits S x m) (hy : |y| ≤ (n:ℤ)) : Fits S (y*x) (n*m) := by
  obtain ⟨v,hv,rfl⟩ := h
  refine ⟨fun i => y*v i,fun i => ?_,?_⟩
  · rw [Nat.cast_mul,abs_mul]
    exact mul_le_mul hy (hv _) (abs_nonneg _) (by positivity)
  · unfold dot
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring

theorem Fits.sum {f : ι → ℤ} (h : ∀ i, Fits S (f i) R) :
    Fits S (∑ i, f i) (Fintype.card ι * R) := by
  unfold Fits at h
  choose v hv he using h
  refine ⟨fun j => ∑ i, v i j,fun j => ?_,?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum
      (g:=fun _ => (R:ℤ)) fun i _ => hv i j) ?_)
    rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul]
  · simp_rw [he,dot]
    simp only [mul_sum]
    rw [sum_comm]

theorem Fits.lift (h : Fits S x R) (B α Δ : ℕ) :
    Fits (advance S B α Δ) (α*x) (Fintype.card ↥S*R) := by
  obtain ⟨v,hv,rfl⟩ := h
  rw [dot,mul_sum]
  apply Fits.sum
  intro i
  have hi : α*i.val ∈ advance S B α Δ :=
    mem_union_left _ (mem_image_of_mem _ i.property)
  rw [← mul_assoc]
  simpa only [Nat.cast_mul,gen] using Fits.basis hi (hv i)

def allGen (S : Finset ℕ) (B : ℕ) := extra (B:ℤ) (gen S)
def index (S : Finset ℕ) (B : ℕ) : Option ↥S → ℕ := fun i => i.elim B Subtype.val

theorem index_mem (S : Finset ℕ) (B : ℕ) (i : Option ↥S) : index S B i ∈ insert B S := by
  cases i with
  | none => exact mem_insert_self _ _
  | some j => exact mem_insert_of_mem j.property

theorem index_cast (S : Finset ℕ) (B : ℕ) (i : Option ↥S) :
    (index S B i:ℤ) = allGen S B i := by cases i <;> rfl

theorem Fits.quad (S : Finset ℕ) (B α Δ : ℕ) {v w : Option ↥S → ℤ}
    (hv : error v m) (hw : error w n) :
    Fits (advance S B α Δ) (Δ*(dot (allGen S B) v * dot (allGen S B) w))
      ((Fintype.card ↥S+1)*((Fintype.card ↥S+1)*(m*n))) := by
  unfold dot
  rw [sum_mul,mul_sum,← Fintype.card_option]
  apply Fits.sum
  intro i
  rw [mul_sum,mul_sum]
  apply Fits.sum
  intro j
  have h : Δ*(index S B i*index S B j) ∈ advance S B α Δ :=
    mem_union_right _ (mem_image.mpr ⟨(index S B i,index S B j),mem_product.mpr
      ⟨index_mem S B i,index_mem S B j⟩,rfl⟩)
  have h1 : |v i*w j| ≤ ((m*n:ℕ):ℤ) := by
    rw [abs_mul,Nat.cast_mul]
    exact mul_le_mul (hv i) (hw j) (abs_nonneg _) (by positivity)
  have h2 := Fits.basis h h1
  rw [Nat.cast_mul,Nat.cast_mul,index_cast,index_cast] at h2
  convert h2 using 1
  ring
end
end E257.Box
end

/- Propagate257 -/
section
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {S : Finset ℕ} {K j m B R α Δ : ℕ} {h : ℤ}
def digitBound (K m : ℕ) := 10*(K+1)*(m+1)
def termBound (K m d : ℕ) := (d+1)*((d+1)*(digitBound K m * digitBound K m))
def nextRadius (K m d R : ℕ) := d*R + places K * (Q K m ^ places K * termBound K m d)

theorem one_term (hj : j ≤ K) (hm : R ≤ m)
    {v : ↥S → ℤ} (hv : error v R)
    {s : StringAt ↥S K} (hs : s ∈ strings ↥S K m)
    (p : Place K) (B α Δ : ℕ) :
    Fits (advance S B α Δ)
      (Δ*project K B (j*(B:ℤ)+dot (gen S) v) (gen S) (s p))
      (termBound K m (Fintype.card ↥S)) := by
  let x := (s p).1
  let q := (s p).2
  let w := extra (2*(j:ℤ)-(2*K+3)+x) (fun i => 2*v i+q i)
  have h1 : dot (allGen S B) (coeff (s p)) = z B (gen S) (s p) := by
    unfold dot
    rw [Fintype.sum_option]
    rfl
  have h2 : dot (allGen S B) w = 2*(j*(B:ℤ)+dot (gen S) v) - (2*K+3)*B +
      z B (gen S) (s p) := by
    rw [dot,Fintype.sum_option]
    simp only [w,allGen,extra,z,dot,mul_add,sum_add_distrib,x,q]
    simp_rw [show ∀ i : ↥S, gen S i * (2*v i) = 2*(gen S i*v i) from fun i => by ring]
    rw [← mul_sum]
    ring
  obtain ⟨hx,hx',hq⟩ := digits hs p
  have hu : 8*(K:ℤ)+4+3*m ≤ digitBound K m := by
    unfold digitBound; push_cast; nlinarith
  have hc : error (coeff (s p)) (digitBound K m) := by
    rintro (_|i)
    · change |(s p).1| ≤ _
      rw [abs_le]; omega
    · exact (hq i).trans (by omega)
  have hw : error w (digitBound K m) := by
    rintro (_|i)
    · change |2*(j:ℤ)-(2*K+3)+(s p).1| ≤ _
      rw [abs_le]; omega
    · change |2*v i+(s p).2 i| ≤ _
      have h3 := abs_le.mp (hv i)
      have h4 := abs_le.mp (hq i)
      rw [abs_le]; omega
  have h3 := Fits.quad S B α Δ hc hw
  rw [h1,h2] at h3
  unfold termBound
  convert h3 using 1
  unfold project Stage.digit
  ring

theorem propagate (hj : j ≤ K) (hm : R ≤ m)
    (hh : Fits S (h-j*(B:ℤ)) R)
    {s : StringAt ↥S K} (hs : s ∈ strings ↥S K m) (α Δ : ℕ) :
    Fits (advance S B α Δ)
      (α*h + Δ*proj K m B h (gen S) s - j*((α*B:ℕ):ℤ))
      (nextRadius K m (Fintype.card ↥S) R) := by
  have hl := hh.lift B α Δ
  obtain ⟨v,hv,he⟩ := hh
  have hh : h = j*(B:ℤ)+dot (gen S) v := by linarith
  have hf : Fits (advance S B α Δ) (Δ*proj K m B h (gen S) s)
      (places K * (Q K m ^ places K * termBound K m (Fintype.card ↥S))) := by
    rw [proj_eq,mul_sum]
    have hterm (p : Place K) : Fits (advance S B α Δ)
        (Δ*((Q K m:ℤ)^pos p * project K B h (gen S) (s p)))
        (Q K m ^ places K * termBound K m (Fintype.card ↥S)) := by
      have hq : 1 ≤ (Q K m:ℤ) := (Q_lb K m).1.le
      have hp : pos p < places K := by
        rw [← count_places]; exact (Fintype.equivFin _ p).isLt
      have hpow : |(Q K m:ℤ)^pos p| ≤ ((Q K m ^ places K:ℕ):ℤ) := by
        rw [abs_of_nonneg (pow_nonneg (zero_le_one.trans hq) _),Nat.cast_pow]
        exact pow_le_pow_right₀ hq hp.le
      rw [mul_left_comm,hh]
      exact (one_term hj hm hv hs p B α Δ).scale hpow
    simpa only [count_places] using Fits.sum hterm
  have hout := hl.add hf
  rw [Nat.cast_mul,show (α:ℤ)*h+Δ*proj K m B h (gen S) s-j*(α*B) =
      (α:ℤ)*(h-j*B)+Δ*proj K m B h (gen S) s by ring]
  exact hout
end
end E257.Box
end

/- ShiftStage257 -/
section
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {S : Finset ℕ} {K H j m B R α Δ s Λ k A : ℕ} {h : ℕ → ℤ}

structure Ready (S : Finset ℕ) (K B R : ℕ) (h : ℕ → ℤ) : Prop where
  affine : ∀ j : ℕ, h j = (2-(j:ℤ))*h 1 + (j-1:ℤ)*h 2
  early : ∀ j : ℕ, 1 ≤ j → j ≤ K → Fits S (h j-j*(B:ℤ)) R

def output (S : Finset ℕ) (K m B α Δ : ℕ) (h : ℤ) (w : StringAt ↥S K) :=
  (α:ℤ)*h + Δ*proj K m B h (gen S) w

theorem start_ready (K R : ℕ) : Ready ∅ K 1 R (fun j => (j:ℤ)) := by
  constructor
  · intro j; push_cast; ring
  · intro j _ _
    refine ⟨fun _ => 0,fun i => by simp,by simp [dot]⟩

theorem Ready.next (h0 : Ready S K B R h) (hm : R ≤ m) (α Δ : ℕ)
    {w : StringAt ↥S K} (hw : w ∈ strings ↥S K m) :
    Ready (advance S B α Δ) K (α*B) (nextRadius K m (Fintype.card ↥S) R)
      (fun j => output S K m B α Δ (h j) w) := by
  constructor
  · intro j
    unfold output proj
    rw [h0.affine j]
    ring
  · intro j hj hj'
    exact propagate hj' hm (h0.early j hj hj') hw α Δ

theorem Ready.through (h0 : Ready S K B R h) (hk : 2 ≤ K) (hj : 1 ≤ j) (hj' : j ≤ H) :
    Fits S (h j-j*(B:ℤ)) (3*H*R) := by
  obtain ⟨v,hv,he⟩ := h0.early 1 (by decide) (by omega)
  obtain ⟨u,hu,hf⟩ := h0.early 2 (by decide) hk
  refine ⟨fun i => (2-(j:ℤ))*v i+(j-1:ℤ)*u i,fun i => ?_,?_⟩
  · push_cast
    exact SmallRadix.radius_transfer _ _ _ _ _ (by omega) (by omega) (hv i) (hu i)
  · have h1 : dot (gen S) (fun i => (2-(j:ℤ))*v i+(j-1:ℤ)*u i) =
        (2-(j:ℤ))*dot (gen S) v + (j-1:ℤ)*dot (gen S) u := by
      unfold dot
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h1,← he,← hf,h0.affine j]
    push_cast
    ring

structure Room (S : Finset ℕ) (K H m R Λ : ℕ) : Prop where
  width : 4*(Fintype.card ↥S+1)*R ≤ m
  gap : Gap ↥S K m Λ
  space : 8*Fintype.card ↥S*(3*(H:ℤ)*R) ≤ Λ

theorem Ready.close (h0 : Ready S K B R h) (hk : 2 ≤ K)
    (hb : Basis (gen S) B Λ) (hr : Room S K H m R Λ) (hj : 1 ≤ j) (hj' : j ≤ H) :
    8*|h j-j*(B:ℤ)| ≤ B := by
  obtain ⟨v,hv,hv'⟩ := h0.through hk hj hj'
  have hΛ : (0:ℤ) < Λ := lt_of_le_of_lt (by positivity) hr.gap.1
  rw [hv']
  exact hb.tiny hΛ _ hv (by push_cast; exact hr.space)

theorem Ready.early_card (h0 : Ready S K B R h) (hr : Room S K H m R Λ)
    (hj : 1 ≤ j) (hj' : j ≤ K) (α Δ : ℕ) :
    (K+1)^8 * ((strings ↥S K m).image (output S K m B α Δ (h j))).card ≤
      (strings ↥S K m).card := by
  obtain ⟨v,hv,he⟩ := h0.early j hj hj'
  exact early_bound (gen S) v hv hr.width hj hj' (by linarith : h j = j*(B:ℤ)+dot (gen S) v) α Δ

theorem Ready.separate (h0 : Ready S K B R h) (hk : 2 ≤ K)
    (hf : Frame s Λ k A B S) (hks : k ≤ s)
    (hr : Room S K H m R Λ) (hj : K+1 ≤ j) (hj' : j ≤ H) (α : ℕ) (hd : 0 < Δ) :
    Set.InjOn (output S K m B α Δ (h j)) (strings ↥S K m) :=
  retained_output (by omega) hj (hf.basis hks) hr.gap
    (h0.close hk (hf.basis hks) hr (by omega) hj') α (by exact_mod_cast hd.ne')
end
end E257.Box
end

/- PowerBound257 -/
section
namespace E257.Box
open Finset
open scoped Classical
noncomputable section

def Short (A n : ℕ) (x : ℤ) := |x| ≤ (A:ℤ)^n
variable {A n m : ℕ} {x y : ℤ}

theorem Short.of_le (h : |x| ≤ (A:ℤ)) : Short A 1 x := by
  simpa [Short] using h

theorem Short.nat (h : n ≤ A) : Short A 1 n := by
  simp [Short,h]

theorem Short.mono (h : Short A n x) (ha : 1 ≤ A) (hn : n ≤ m) : Short A m x :=
  le_trans h (pow_le_pow_right₀ (by exact_mod_cast ha) hn)

theorem Short.mul (hx : Short A n x) (hy : Short A m y) : Short A (n+m) (x*y) := by
  unfold Short
  rw [abs_mul,pow_add]
  exact mul_le_mul hx hy (abs_nonneg _) (by positivity)

theorem Short.add (hx : Short A n x) (hy : Short A n y) (ha : 2 ≤ A) :
    Short A (n+1) (x+y) := by
  have ha' : (2:ℤ) ≤ A := by exact_mod_cast ha
  unfold Short
  rw [pow_succ]
  exact (abs_add_le _ _).trans ((add_le_add hx hy).trans
    (by linarith [mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ (A:ℤ)^n)]))

theorem Short.sub (hx : Short A n x) (hy : Short A n y) (ha : 2 ≤ A) :
    Short A (n+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add (by simpa [Short] using hy) ha

theorem Short.diff (hx : Short A n x) (hy : Short A n y) (ha : 2 ≤ A) :
    (x-y).natAbs ≤ A^(n+1) := by
  have hh : |x-y| ≤ (A:ℤ)^(n+1) := hx.sub hy ha
  rw [← Int.natCast_natAbs] at hh
  exact_mod_cast hh

theorem Short.abs (hx : Short A n x) : x.natAbs ≤ A^n := by
  unfold Short at hx
  rw [← Int.natCast_natAbs] at hx
  exact_mod_cast hx

theorem Short.sum {ι : Type*} [Fintype ι] (hc : Fintype.card ι ≤ A)
    {f : ι → ℤ} (hf : ∀ i, Short A n (f i)) : Short A (n+1) (∑ i, f i) := by
  unfold Short
  have h := sum_le_card_nsmul univ (fun i => |f i|) ((A:ℤ)^n) (fun i _ => hf i)
  rw [card_univ,nsmul_eq_mul] at h
  rw [pow_succ']
  exact (abs_sum_le_sum_abs _ _).trans (h.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)))

variable {S : Finset ℕ} {K H B R Λ j k s : ℕ} {w : StringAt ↥S K} {h : ℕ → ℤ}

structure Sized (S : Finset ℕ) (K H m R A B Λ : ℕ) : Prop where
  basis : Basis (gen S) B Λ
  room : Room S K H m R Λ
  large : 8*(K+H+1) ≤ A
  coeff : Λ ≤ A
  place : places K ≤ A
  top : B ≤ A

theorem Sized.large2 (u : Sized S K H m R A B Λ) : 2 ≤ A := by
  have := u.large; omega

theorem Sized.eq_pow (u : Sized S K H m R A B Λ) (p : Place K) :
    Short A 1 ((Q K m:ℤ)^pos p) := by
  have hq := (Q_lb K m).1.le
  have hp : pos p < places K := by
    rw [← count_places]; exact (Fintype.equivFin _ p).isLt
  have hh : (Q K m:ℤ)^places K ≤ Λ := by
    refine le_trans (le_mul_of_one_le_left (by positivity)
      (show (1:ℤ) ≤ Fintype.card ↥S + (1:ℤ) by omega)) u.room.gap.1.le
  apply Short.of_le
  rw [abs_of_nonneg (pow_nonneg (zero_le_one.trans hq) _)]
  exact (pow_le_pow_right₀ hq hp.le).trans (hh.trans (by exact_mod_cast u.coeff))

theorem Sized.shift (u : Sized S K H m R A B Λ) (hk : 2 ≤ K)
    (hr : Ready S K B R h) (hj : 1 ≤ j) (hj' : j ≤ H) : Short A 3 (h j) := by
  have h1 : Short A 1 (h j-j*(B:ℤ)) := by
    have hh := hr.close hk u.basis u.room hj hj'
    apply Short.of_le
    have := u.top
    omega
  have h2 : Short A 1 j := Short.nat (by have := u.large; omega)
  simpa only [sub_add_cancel] using (h1.mono (by have := u.large; omega) (by decide : 1 ≤ 2)).add
    (h2.mul (Short.nat u.top)) u.large2

theorem Sized.z_bounds (u : Sized S K H m R A B Λ) (hw : w ∈ strings ↥S K m)
    (p : Place K) : 0 < z B (gen S) (w p) ∧ Short A 3 (z B (gen S) (w p)) := by
  obtain ⟨hx,hx',hv⟩ := digits hw p
  have hl : (0:ℤ) < Λ := lt_of_le_of_lt (by positivity) u.room.gap.1
  have ht := u.basis.tiny hl _ hv u.room.gap.2
  have h1 := u.basis.high
  have h2 : Short A 1 (dot (gen S) (w p).2) :=
    Short.of_le (by have := u.top; omega)
  have h3 : Short A 1 (w p).1 := Short.of_le (by
    have := u.large; rw [abs_of_pos (by omega)]; omega)
  unfold z
  constructor
  · have h4 := (abs_le.mp (le_refl |dot (gen S) (w p).2|)).1
    linarith [mul_le_mul_of_nonneg_left hx h1.le]
  · exact ((Short.nat u.top).mul h3).add
      (h2.mono (by have := u.large; omega) (by decide)) u.large2
end
end E257.Box
end

/- UV257 -/
section
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {S : Finset ℕ} {K H m B R Λ j A : ℕ} {w : StringAt ↥S K} {h : ℕ → ℤ}

theorem Sized.U_bound (u : Sized S K H m R A B Λ) (hw : w ∈ strings ↥S K m) :
    0 ≤ U K m B (gen S) w ∧ Short A 6 (U K m B (gen S) w) := by
  unfold U
  constructor
  · exact mul_nonneg (by decide) (sum_nonneg fun p _ =>
      mul_nonneg (by positivity) (u.z_bounds hw p).1.le)
  · have h2 : Short A 1 2 := Short.of_le (by norm_num; have := u.large; omega)
    have hc : Fintype.card (Place K) ≤ A := by rw [count_places]; exact u.place
    exact h2.mul (Short.sum hc fun p => (u.eq_pow p).mul (u.z_bounds hw p).2)

theorem Sized.V_bound (u : Sized S K H m R A B Λ) (hw : w ∈ strings ↥S K m) :
    Short A 9 (V K m B (gen S) w) := by
  have h2 : Short A 1 (2*(K:ℤ)+3) :=
    Short.of_le (by rw [abs_of_nonneg (by positivity)]; have := u.large; omega)
  have hc : Fintype.card (Place K) ≤ A := by rw [count_places]; exact u.place
  apply Short.sum (n:=8) hc
  intro p
  have hz := (u.z_bounds hw p).2
  have h1 := ((h2.mul (Short.nat u.top)).mul hz).mono
    (by have := u.large; omega) (by decide : 1+1+3 ≤ 6)
  have h3 := hz.mul hz
  rw [← sq] at h3
  exact (u.eq_pow p).mul (h1.sub h3 u.large2)

theorem Sized.proj_bound (u : Sized S K H m R A B Λ) (hw : w ∈ strings ↥S K m)
    (hk : 2 ≤ K) (hr : Ready S K B R h) (hj : 1 ≤ j) (hj' : j ≤ H) :
    Short A 10 (proj K m B (h j) (gen S) w) :=
  ((u.shift hk hr hj hj').mul (u.U_bound hw).2).sub (u.V_bound hw) u.large2

theorem Sized.no_cross (u : Sized S K H m R A B Λ) (hk : 2 ≤ K)
    {w' : StringAt ↥S K} (hw : w ∈ strings ↥S K m) (hw' : w' ∈ strings ↥S K m)
    {h' : ℕ → ℤ} (hr : Ready S K B R h) (hr' : Ready S K B R h')
    (hj : 1 ≤ j) (hj' : j ≤ H) {j' : ℕ} (hj1 : 1 ≤ j') (hj2 : j' ≤ H)
    {α Δ : ℕ} (hα : Δ*A^11 < α)
    (he : output S K m B α Δ (h j) w = output S K m B α Δ (h' j') w') :
    h j = h' j' := by
  have h1 := (u.proj_bound hw' hk hr' hj1 hj2).sub (u.proj_bound hw hk hr hj hj') u.large2
  unfold Short at h1
  have he' : (α:ℤ)*(h j-h' j') = Δ*(proj K m B (h' j') (gen S) w' -
      proj K m B (h j) (gen S) w) := by unfold output at he; linarith
  have hh := congrArg abs he'
  rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),
    abs_of_nonneg (Int.natCast_nonneg _)] at hh
  by_contra hn
  have h2 := le_mul_of_one_le_right (Int.natCast_nonneg α) (Int.one_le_abs (sub_ne_zero.mpr hn))
  rw [hh] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg Δ))
  exact hα.not_ge (by exact_mod_cast h3)
end
end E257.Box
end

/- BandModel257 -/
section
namespace E257.Sieve
open Real
noncomputable section

/-- Truncated inclusion-exclusion, defined by singling out the first modulus. -/
def tr (f : ℕ → ℝ) : ℕ → List ℕ → ℝ
  | 0, _ => 1
  | _+1, [] => 1
  | k+1, p::L => tr f (k+1) L - f p * tr f k L

def avoid (f : ℕ → ℝ) (L : List ℕ) := (L.map fun p => 1 - f p).prod
def load (f : ℕ → ℝ) (L : List ℕ) := (L.map f).sum

variable {f : ℕ → ℝ} {L : List ℕ}

@[simp] theorem avoid_nil : avoid f [] = 1 := rfl
@[simp] theorem avoid_cons (p : ℕ) :
    avoid f (p::L) = (1-f p)*avoid f L := by simp [avoid]
@[simp] theorem tr_nil (k : ℕ) : tr f k [] = 1 := by cases k <;> rfl
@[simp] theorem load_nil : load f [] = 0 := rfl
@[simp] theorem load_cons (p : ℕ) : load f (p::L) = f p + load f L := by simp [load]

theorem avoid_mem (h : ∀ p ∈ L, 0 ≤ f p ∧ f p ≤ 1) :
    0 ≤ avoid f L ∧ avoid f L ≤ 1 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.forall_mem_cons] at h
    rw [avoid_cons]
    obtain ⟨ha,hb⟩ := ih h.2
    exact ⟨mul_nonneg (by linarith [h.1]) ha, mul_le_one₀ (by linarith [h.1]) ha hb⟩

theorem bracket (h : ∀ p ∈ L, 0 ≤ f p ∧ f p ≤ 1) (k : ℕ) :
    tr f (2*k+1) L ≤ avoid f L ∧ avoid f L ≤ tr f (2*k) L := by
  induction L generalizing k with
  | nil => simp
  | cons p L ih =>
    have old := h
    simp only [List.forall_mem_cons] at h
    have hh := ih h.2 k
    constructor
    · rw [tr,avoid_cons,sub_mul,one_mul]
      exact sub_le_sub hh.1 (mul_le_mul_of_nonneg_left hh.2 h.1.1)
    · cases k with
      | zero => exact (avoid_mem old).2
      | succ k =>
        rw [show 2*(k+1) = (2*k+1)+1 by omega,tr,avoid_cons,sub_mul,one_mul]
        rw [show 2*(k+1) = (2*k+1)+1 by omega] at hh
        exact sub_le_sub hh.2 (mul_le_mul_of_nonneg_left (ih h.2 k).1 h.1.1)

theorem lower_prod (h : ∀ p ∈ L, 0 ≤ f p ∧ f p ≤ 1/2) :
    exp (-2*load f L) ≤ avoid f L := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.forall_mem_cons] at h
    rw [load_cons,mul_add,Real.exp_add,avoid_cons]
    refine mul_le_mul ?_ (ih h.2) (exp_pos _).le (by linarith [h.1])
    rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*f p))
      (show 0 ≤ 1-f p by linarith [h.1])
    nlinarith [h.1.1,h.1.2]

/-- For arbitrary real probabilities. A generating function evaluated at 2
    replaces a factorial estimate of the neglected terms. -/
theorem tr_error (h : ∀ p ∈ L, 0 ≤ f p ∧ f p ≤ 1) (k : ℕ) :
    |tr f k L - avoid f L| * 2^k ≤ exp (2*load f L) := by
  induction L generalizing k with
  | nil => simp
  | cons p L ih =>
    have old := h
    simp only [List.forall_mem_cons] at h
    cases k with
    | zero =>
      rw [tr,pow_zero,mul_one,abs_of_nonneg (sub_nonneg.mpr (avoid_mem old).2)]
      have hpos : 0 ≤ load f (p::L) := List.sum_nonneg (by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
        exact (old i hi).1)
      linarith [add_one_le_exp (2*load f (p::L)),(avoid_mem old).1]
    | succ k =>
      rw [tr,avoid_cons,show tr f (k+1) L - f p * tr f k L - (1-f p)*avoid f L =
            (tr f (k+1) L-avoid f L) - f p*(tr f k L-avoid f L) by ring,
          load_cons,mul_add,Real.exp_add]
      refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)).trans ?_
      rw [abs_mul,abs_of_nonneg h.1.1,add_mul]
      have he := mul_le_mul_of_nonneg_left (ih h.2 k) (show 0 ≤ 2*f p by linarith [h.1])
      have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (2*f p)) (exp_pos (2*load f L)).le
      have h1 := ih h.2 (k+1)
      rw [pow_succ] at h1 ⊢
      linarith

theorem exp_half_le_two : Real.exp (1/2) ≤ 2 := by
  have h := Real.add_one_le_exp (-(1/2))
  rw [Real.exp_neg] at h
  have hh := mul_le_mul_of_nonneg_right h (exp_pos (1/2)).le
  rw [inv_mul_cancel₀ (exp_pos _).ne'] at hh
  linarith

theorem tr_relative {r k : ℕ} (h : ∀ p ∈ L, 0 ≤ f p ∧ f p ≤ 1/2)
    (hc : 4*load f L ≤ (k:ℝ)/2-r/2) :
    |tr f k L - avoid f L| * 2^r ≤ avoid f L := by
  have ht := tr_error (f:=f) (L:=L) (fun p hp => ⟨(h p hp).1,by linarith [(h p hp).2]⟩) k
  have hr : r ≤ k := by
    have h0 : 0 ≤ load f L := List.sum_nonneg (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact (h i hi).1)
    exact_mod_cast (show (r:ℝ) ≤ k by linarith)
  have hpow : exp (4*load f L) ≤ 2^(k-r) := by
    refine le_trans (b:=exp ((↑(k-r):ℝ)*(1/2))) (Real.exp_le_exp.mpr ?_) ?_
    · rw [Nat.cast_sub hr]; linarith
    · rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le exp_half_le_two _
  apply le_trans _ (lower_prod h)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(k-r) by positivity)
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le hr]
  refine ht.trans ?_
  calc
    _ = exp (-2*load f L) * exp (4*load f L) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (exp_pos _).le
end
end E257.Sieve
end

/- BandCRT257 -/
section
/- Finite residue counts. All intervals have been translated to [0,n).
   The argument works for any positive, pairwise coprime moduli. -/
namespace E257.Sieve
open Finset
noncomputable section
abbrev Rules := ℕ → Finset ℕ
abbrev Weight := ℕ → ℝ

def stat (n m a : ℕ) (w : Weight) :=
  ∑ x ∈ range n, if x ≡ a [MOD m] then w x else 0

def Approx (n q : ℕ) (w : Weight) (v E : ℝ) : Prop :=
  ∀ m a : ℕ, 0 < m → Nat.Coprime m q →
    |stat n m a w - (n:ℝ) / m * v| ≤ E

def hit (R : Rules) (p x : ℕ) : ℝ := if x % p ∈ R p then 1 else 0
def frac (R : Rules) (p : ℕ) : ℝ := ((R p).card : ℝ) / p

variable {n q p : ℕ} {w w' : Weight} {v v' E E' : ℝ}

theorem flat (n q : ℕ) : Approx n q (fun _ => 1) 1 1 := by
  intro m a hm _
  have he : stat n m a (fun _ => 1) = ((n.count (· ≡ a [MOD m]) : ℕ) : ℝ) := by
    simp [stat,Nat.count_eq_card_filter_range]
  rw [he,Nat.count_modEq_card n hm a,mul_one]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hr : (↑(n%m):ℝ) < m := by exact_mod_cast Nat.mod_lt n hm
  have hq : (↑(n/m):ℝ) * m + ↑(n%m) = n := by
    rw [mul_comm]; exact_mod_cast Nat.div_add_mod n m
  have h1 : (↑(n/m):ℝ) ≤ (n:ℝ)/m := (le_div_iff₀ hm').mpr (by
    linarith [show (0:ℝ) ≤ ↑(n%m) by positivity])
  have h2 : (n:ℝ)/m ≤ ↑(n/m)+1 := (div_le_iff₀ hm').mpr (by linarith)
  split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

theorem Approx.enlarge (h : Approx n q w v E) (he : E ≤ E') :
    Approx n q w v E' := fun m a hm hq => (h m a hm hq).trans he

theorem Approx.weaken (h : Approx n q w v E) :
    Approx n (p*q) w v E :=
  fun m a hm hq => h m a hm (Nat.coprime_mul_iff_right.mp hq).2

theorem Approx.sub (h : Approx n q w v E) (g : Approx n q w' v' E') :
    Approx n q (fun x => w x - w' x) (v-v') (E+E') := by
  intro m a hm hq
  have he : stat n m a (fun x => w x - w' x) = stat n m a w - stat n m a w' := by
    unfold stat
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by split <;> simp_all only [sub_zero])
  rw [he,show stat n m a w - stat n m a w' - (n:ℝ)/m*(v-v') =
    (stat n m a w - (n:ℝ)/m*v) - (stat n m a w' - (n:ℝ)/m*v') by ring]
  exact (abs_sub _ _).trans (add_le_add (h m a hm hq) (g m a hm hq))

theorem Approx.add (h : Approx n q w v E) (g : Approx n q w' v' E') :
    Approx n q (fun x => w x + w' x) (v+v') (E+E') := by
  intro m a hm hq
  have he : stat n m a (fun x => w x + w' x) = stat n m a w + stat n m a w' := by
    unfold stat
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by split <;> simp_all only [add_zero])
  rw [he,show stat n m a w + stat n m a w' - (n:ℝ)/m*(v+v') =
    (stat n m a w - (n:ℝ)/m*v) + (stat n m a w' - (n:ℝ)/m*v') by ring]
  exact (abs_add_le _ _).trans (add_le_add (h m a hm hq) (g m a hm hq))

def join (m p : ℕ) (hc : m.Coprime p) (a b : ℕ) := (Nat.chineseRemainder hc a b).val

theorem join_iff {m : ℕ} (hc : m.Coprime p) (x a b : ℕ) (hb : b < p) :
    x ≡ join m p hc a b [MOD m*p] ↔ x ≡ a [MOD m] ∧ x%p = b := by
  obtain ⟨h₁,h₂⟩ := (Nat.chineseRemainder hc a b).property
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  unfold join
  have h : x ≡ b [MOD p] ↔ x%p = b := by unfold Nat.ModEq; rw [Nat.mod_eq_of_lt hb]
  rw [← h]
  exact ⟨fun ⟨u,t⟩ => ⟨u.trans h₁,t.trans h₂⟩,
    fun ⟨u,t⟩ => ⟨u.trans h₁.symm,t.trans h₂.symm⟩⟩

theorem Approx.mask {R : Rules} (h : Approx n q w v E) (hp : 0 < p)
    (hc : p.Coprime q) (hr : R p ⊆ range p) :
    Approx n (p*q) (fun x => hit R p x * w x) (frac R p * v) ((R p).card*E) := by
  intro m a hm hq
  obtain ⟨hmp,hmq⟩ := Nat.coprime_mul_iff_right.mp hq
  have he : stat n m a (fun x => hit R p x*w x) =
      ∑ b ∈ R p, stat n (m*p) (join m p hmp a b) w := by
    unfold stat
    rw [sum_comm (s:=R p)]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_congr (s₁:=R p) (s₂:=R p) (g:=fun b =>
       if x ≡ a [MOD m] ∧ x%p = b then w x else 0) rfl
       (fun b hb => by simp only [join_iff hmp x a b (mem_range.mp (hr hb))])]
    by_cases hx : x ≡ a [MOD m] <;> simp [hx,hit,ite_mul]
  have hv : (n:ℝ)/m*(frac R p*v) = ∑ _b ∈ R p, (n:ℝ)/(↑(m*p):ℝ)*v := by
    rw [sum_const,nsmul_eq_mul,Nat.cast_mul]
    unfold frac
    ring
  rw [he,hv,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hd := sum_le_sum (s:=R p) (fun b _ =>
      h (m*p) (join m p hmp a b) (Nat.mul_pos hm hp) (hmq.mul_left hc))
  simpa using hd
end
end E257.Sieve
end

/- BandTransfer257 -/
section
namespace E257.Sieve
open Finset Real
noncomputable section

/-- Total number of forbidden classes in a single band, plus one. -/
def cost (R : Rules) (L : List ℕ) := 1 + load (fun p => ↑(R p).card) L
theorem cost_one (R : Rules) (L : List ℕ) : 1 ≤ cost R L := by
  refine le_add_of_nonneg_right ?_
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  exact Nat.cast_nonneg _
theorem cost_cons (R : Rules) (p : ℕ) (L : List ℕ) :
    cost R (p::L) = cost R L + (R p).card := by
  rw [cost,cost,load_cons]; ring

variable {R : Rules} {n q : ℕ} {w : Weight} {v E : ℝ} {L : List ℕ}

theorem Approx.further (h : Approx n q w v E) {t : ℕ} (ht : q ∣ t) :
    Approx n t w v E := fun m a hm hc => h m a hm (hc.of_dvd_right ht)

theorem Approx.trunc (h : Approx n q w v E) (he : 0 ≤ E)
    (hr : ∀ p ∈ L, R p ⊆ range p)
    (hp : ∀ p ∈ L, Nat.Prime p)
    (hu : L.Nodup) (hc : L.prod.Coprime q) (k : ℕ) :
    Approx n (L.prod * q) (fun x => tr (fun p => hit R p x) k L * w x)
      (tr (frac R) k L * v) (cost R L ^ k * E) := by
  induction L generalizing k with
  | nil =>
    simpa [cost] using h
  | cons p L ih =>
    simp only [List.forall_mem_cons] at hr hp
    rw [List.nodup_cons] at hu
    rw [List.prod_cons,Nat.coprime_mul_iff_left] at hc
    rw [List.prod_cons,mul_assoc]
    have hcp : p.Coprime (L.prod * q) := by
      refine Nat.Coprime.mul_right (Nat.coprime_list_prod_right_iff.mpr ?_) hc.1
      exact fun i hi => (Nat.coprime_primes hp.1 (hp.2 i hi)).mpr
        (fun heq => hu.1 (heq.symm ▸ hi))
    have ha := ih hr.2 hp.2 hu.2 hc.2
    cases k with
    | zero =>
      simpa [tr,mul_assoc] using (h.further (dvd_mul_left q (p * L.prod)))
    | succ k =>
      have ht := (Approx.weaken (p:=p) (ha (k+1))).sub
        ((ha k).mask hp.1.pos hcp hr.1)
      simp only [tr,sub_mul,mul_assoc]
      refine ht.enlarge ?_
      have h0 := cost_one R L
      have h1 : cost R L ≤ cost R (p::L) := by
        rw [cost_cons]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
      rw [pow_succ,pow_succ]
      calc
        _ = cost R L ^ k * cost R (p::L) * E := by rw [cost_cons]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (zero_le_one.trans h0) h1 k) (zero_le_one.trans (h0.trans h1))) he

structure Band where
  ps : List ℕ
  order : ℕ
  precision : ℕ

namespace Band
def valid (B : Band) (R : Rules) : Prop :=
  (∀ p ∈ B.ps, (R p).card * 2 ≤ p) ∧
  4 * load (frac R) B.ps ≤ ((B.order:ℝ)*2)/2 - B.precision/2

def eps (B : Band) := 1 / (2:ℝ)^B.precision
def work (B : Band) (R : Rules) := cost R B.ps ^ (2*B.order+1)
def dens (B : Band) (R : Rules) := avoid (frac R) B.ps
def hi (B : Band) (f : ℕ → ℝ) := tr f (2*B.order) B.ps
def lo (B : Band) (f : ℕ → ℝ) := tr f (2*B.order+1) B.ps

theorem probs {B : Band} (h : B.valid R) (p : ℕ) (hp : p ∈ B.ps) :
    0 ≤ frac R p ∧ frac R p ≤ 1/2 := by
  unfold frac
  refine ⟨by positivity,?_⟩
  by_cases hz : p = 0
  · simp [hz]
  have hd : (0:ℝ) < p := by positivity
  have ht : ((R p).card:ℝ)*2 ≤ p := by exact_mod_cast h.1 p hp
  exact (div_le_iff₀ hd).mpr (by linarith)

theorem hi_lo {B : Band} (h : B.valid R) :
    B.dens R ≤ B.hi (frac R) ∧ B.lo (frac R) ≤ B.dens R ∧
    B.hi (frac R) - B.lo (frac R) ≤ 2*B.eps*B.hi (frac R) := by
  have hp := probs h
  have ht := bracket (f:=frac R) (L:=B.ps)
    (fun p hn => ⟨(hp p hn).1,by linarith [(hp p hn).2]⟩) B.order
  refine ⟨ht.2,ht.1,?_⟩
  have aux (k : ℕ) (hk : 2*B.order ≤ k) :
      |tr (frac R) k B.ps - B.dens R| ≤ B.eps * B.hi (frac R) := by
    have hc : 4 * load (frac R) B.ps ≤ (k:ℝ)/2 - B.precision/2 := by
      have hi : (2:ℝ)*B.order ≤ k := by exact_mod_cast hk
      linarith [h.2]
    have ha := tr_relative hp hc
    rw [eps,one_div,inv_mul_eq_div]
    exact (le_div_iff₀ (by positivity)).mpr (ha.trans ht.2)
  have h1 := (abs_le.mp (aux (2*B.order) le_rfl)).2
  have h2 := (abs_le.mp (aux (2*B.order+1) (by omega))).1
  change B.hi (frac R) - B.dens R ≤ _ at h1
  change _ ≤ B.lo (frac R) - B.dens R at h2
  linarith

theorem mass_pos {B : Band} (h : B.valid R) : 0 < B.dens R :=
  (Real.exp_pos _).trans_le (lower_prod (probs h))
theorem work_pos (B : Band) (R : Rules) : 0 < B.work R :=
  pow_pos (zero_lt_one.trans_le (cost_one R _)) _
end Band
end
end E257.Sieve
end

/- BandEnvelope257 -/
section
namespace E257.Sieve
open Finset Real
noncomputable section

abbrev Bands := List Band
def mods (s : Bands) : List ℕ := (s.map Band.ps).flatten
def mass (R : Rules) (s : Bands) := avoid (frac R) (mods s)
def out (R : Rules) (s : Bands) (x : ℕ) := avoid (fun p => hit R p x) (mods s)
def loss (s : Bands) : ℝ := (s.map fun B => 2*B.eps).sum
def expense (R : Rules) (s : Bands) : ℝ := (s.map fun B => 3*B.work R).prod

structure Valid (R : Rules) (s : Bands) : Prop where
  prime : ∀ p ∈ mods s, Nat.Prime p
  once : (mods s).Nodup
  residues : ∀ p ∈ mods s, R p ⊆ range p
  band : ∀ B ∈ s, B.valid R

variable {R : Rules} {n : ℕ} {B : Band} {s : Bands}

@[simp] theorem mods_cons : mods (B::s) = B.ps ++ mods s := by simp [mods]
@[simp] theorem mass_cons : mass R (B::s) = B.dens R * mass R s := by
  simp [mass,avoid,Band.dens]
@[simp] theorem out_cons (x : ℕ) :
    out R (B::s) x = avoid (fun p => hit R p x) B.ps * out R s x := by simp [out,avoid]
@[simp] theorem loss_cons : loss (B::s) = 2*B.eps+loss s := by simp [loss]
@[simp] theorem expense_cons : expense R (B::s) = 3*B.work R * expense R s := by simp [expense]

theorem Valid.tail (h : Valid R (B::s)) : Valid R s where
  prime p hp := h.prime p (by simp [hp])
  once := (List.nodup_append.mp (mods_cons ▸ h.once)).2.1
  residues p hp := h.residues p (by simp [hp])
  band i hi := h.band i (by simp [hi])

theorem Valid.mass_pos (h : Valid R s) : 0 < mass R s := by
  induction s with
  | nil => exact zero_lt_one
  | cons B s ih =>
    rw [mass_cons]
    exact mul_pos (Band.mass_pos (h.band B (by simp))) (ih h.tail)

theorem expense_pos (R : Rules) (s : Bands) : 0 < expense R s := by
  induction s with
  | nil => exact zero_lt_one
  | cons B s ih =>
    rw [expense_cons]
    exact mul_pos (mul_pos (by norm_num) (B.work_pos R)) ih

theorem hit_mem (R : Rules) (x p : ℕ) : 0 ≤ hit R p x ∧ hit R p x ≤ 1 := by
  unfold hit; split <;> simp

theorem out_nonneg (R : Rules) (s : Bands) (x : ℕ) : 0 ≤ out R s x :=
  (avoid_mem (L:=mods s) (f:=fun p => hit R p x) fun p _ => hit_mem R x p).1

/-- The upper weight U bounds the survival indicator. D bounds its excess.
    The last two fields control the exact independent-model masses. -/
structure Envelope (n : ℕ) (R : Rules) (s : Bands) where
  U : Weight
  D : Weight
  u : ℝ
  d : ℝ
  above : ∀ x, out R s x ≤ U x
  gap : ∀ x, U x - out R s x ≤ D x
  upper : Approx n (mods s).prod U u (expense R s)
  err : Approx n (mods s).prod D d (expense R s)
  major : mass R s ≤ u
  slack : u - mass R s ≤ loss s * u
  small : d ≤ loss s * u

theorem transfer {w : Weight} {v : ℝ} (h : Valid R (B::s))
    (hw : Approx n (mods s).prod w v (expense R s)) (k : ℕ) (hk : k ≤ 2*B.order+1) :
    Approx n (mods (B::s)).prod
      (fun x => tr (fun p => hit R p x) k B.ps * w x)
      (tr (frac R) k B.ps * v) (B.work R * expense R s) := by
  have hpr : ∀ p ∈ B.ps, Nat.Prime p := fun p hp => h.prime p (by simp [hp])
  have hd := List.nodup_append.mp (show (B.ps ++ mods s).Nodup by rw [← mods_cons]; exact h.once)
  have hc : B.ps.prod.Coprime (mods s).prod := by
    apply Nat.coprime_list_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_list_prod_right_iff.mpr
    intro i hi
    exact (Nat.coprime_primes (hpr p hp) (h.tail.prime i hi)).mpr
      (hd.2.2 p hp i hi)
  rw [mods_cons,List.prod_append]
  exact (hw.trunc (expense_pos R s).le (fun p hp => h.residues p (by simp [hp]))
    hpr hd.1 hc k).enlarge
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (cost_one R _) hk) (expense_pos R s).le)

def Envelope.start (n : ℕ) (R : Rules) : Envelope n R [] where
  U := fun _ => 1
  D := fun _ => 0
  u := 1
  d := 0
  above _ := le_rfl
  gap _ := sub_self _ |>.le
  upper := flat n 1
  err := by intro m a _ _; simp [stat,expense]
  major := le_rfl
  slack := by simp [mass,mods,loss]
  small := by simp [loss]

theorem gap_combine {a h l v u d : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hlo : l ≤ a) (hhi : a ≤ h) (hu : v ≤ u) (hd : u-v ≤ d) :
    h*u - a*v ≤ h*d + (h*u-l*u) := by
  have h1 := mul_le_mul_of_nonneg_left hd (ha.trans hhi)
  have h2 := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hhi)
  have h3 := mul_le_mul_of_nonneg_right hlo (hv.trans hu)
  linarith

def Envelope.step (h : Valid R (B::s)) (z : Envelope n R s) : Envelope n R (B::s) := by
  let H := fun x => B.hi (fun p => hit R p x)
  let L := fun x => B.lo (fun p => hit R p x)
  have hb := h.band B (by simp)
  obtain ⟨hm,hl,hgap⟩ := Band.hi_lo hb
  have h0 := (Band.mass_pos hb).le
  have hv := h.tail.mass_pos.le
  have hU := hv.trans z.major
  have hH := h0.trans hm
  have hcost := mul_nonneg (B.work_pos R).le (expense_pos R s).le
  have hsm : B.hi (frac R)*z.u - B.dens R*mass R s ≤
      (2*B.eps + loss s) * (B.hi (frac R)*z.u) := by
    have h1 := mul_le_mul_of_nonneg_right hgap hU
    have h2 := mul_le_mul_of_nonneg_left z.slack hH
    have h3 := mul_le_mul_of_nonneg_right hl hU
    have h4 := mul_le_mul_of_nonneg_left z.major (sub_nonneg.mpr hm)
    linarith
  refine ⟨fun x => H x*z.U x,fun x => H x*z.D x + (H x*z.U x-L x*z.U x),
    B.hi (frac R)*z.u,B.hi (frac R)*z.d+(B.hi (frac R)*z.u-B.lo (frac R)*z.u),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    rw [out_cons]
    have htop := bracket (L:=B.ps) (f:=fun p => hit R p x) (fun p _ => hit_mem R x p) B.order
    have hm' := (avoid_mem (L:=B.ps) (f:=fun p => hit R p x) (fun p _ => hit_mem R x p)).1
    exact mul_le_mul htop.2 (z.above x) (out_nonneg R s x) (hm'.trans htop.2)
  · intro x
    rw [out_cons]
    have htop := bracket (L:=B.ps) (f:=fun p => hit R p x) (fun p _ => hit_mem R x p) B.order
    exact gap_combine (avoid_mem (fun p _ => hit_mem R x p)).1 (out_nonneg R s x)
      htop.1 htop.2 (z.above x) (z.gap x)
  · rw [expense_cons]
    exact (transfer h z.upper _ (Nat.le_succ _)).enlarge (by linarith)
  · rw [expense_cons]
    refine ((transfer h z.err _ (Nat.le_succ _)).add
      ((transfer h z.upper _ (Nat.le_succ _)).sub (transfer h z.upper _ le_rfl))).enlarge ?_
    linarith
  · rw [mass_cons]; exact mul_le_mul hm z.major hv hH
  · rw [mass_cons,loss_cons]; exact hsm
  · rw [loss_cons]
    have h1 := mul_le_mul_of_nonneg_right hgap hU
    have h2 := mul_le_mul_of_nonneg_left z.small hH
    linarith

def envelope (n : ℕ) (h : Valid R s) : Envelope n R s := by
  induction s with
  | nil => exact Envelope.start n R
  | cons B s ih => exact (ih h.tail).step h
end
end E257.Sieve
end

/- BandCount257 -/
section
namespace E257.Sieve
open Finset Real
noncomputable section
open scoped Classical

def survivors (n : ℕ) (R : Rules) (s : Bands) :=
  (range n).filter fun x => ∀ p ∈ mods s, x%p ∉ R p
def classCount (S : Finset ℕ) (m a : ℕ) : ℝ :=
  ↑(S.filter (fun x => x ≡ a [MOD m])).card

variable {R : Rules} {s : Bands} {n m a : ℕ}

theorem avoid_indicator (R : Rules) (x : ℕ) (L : List ℕ) :
    avoid (fun p => hit R p x) L = if ∀ p ∈ L, x%p ∉ R p then 1 else 0 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [avoid_cons,ih]
    by_cases hp : x%p ∈ R p <;> simp [hit,hp]

theorem stat_survivors (n m a : ℕ) (R : Rules) (s : Bands) :
    stat n m a (out R s) = classCount (survivors n R s) m a := by
  unfold stat out survivors classCount
  rw [filter_filter,← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  rw [avoid_indicator]
  by_cases hx : x ≡ a [MOD m] <;> simp [hx]

theorem stat_total (n : ℕ) (R : Rules) (s : Bands) :
    stat n 1 0 (out R s) = (survivors n R s).card := by
  rw [stat_survivors]
  simp [classCount,Nat.modEq_one]

theorem stat_le {w w' : Weight} (h : ∀ x, w x ≤ w' x) :
    stat n m a w ≤ stat n m a w' :=
  sum_le_sum fun x _ => by split; exact h x; exact le_rfl

theorem upper_class (h : Valid R s) (hs : loss s ≤ 1/4) (hm : 0 < m)
    (hcop : m.Coprime (mods s).prod) (n a : ℕ) :
    classCount (survivors n R s) m a ≤ (n:ℝ)/m * (2*mass R s) + expense R s := by
  let z := envelope n h
  rw [← stat_survivors]
  refine (stat_le z.above).trans ?_
  have hu := h.mass_pos.le.trans z.major
  have h1 : z.u ≤ 2*mass R s := by
    linarith [mul_le_mul_of_nonneg_right hs hu,z.slack,h.mass_pos]
  have h2 := (abs_le.mp (z.upper m a hm hcop)).2
  linarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ (n:ℝ)/m by positivity)]

theorem lower_total (h : Valid R s) (hs : loss s ≤ 1/4)
    (he : 8*expense R s ≤ n*mass R s) :
    n*mass R s ≤ 2*(survivors n R s).card := by
  let z := envelope n h
  have hu := h.mass_pos.le.trans z.major
  have h1 : z.u-z.d ≥ 3/4 * mass R s := by
    linarith [mul_le_mul_of_nonneg_right hs hu,z.small,z.major]
  have h2 := (abs_le.mp (z.upper 1 0 (by decide) (Nat.coprime_one_left _))).1
  have h3 := (abs_le.mp (z.err 1 0 (by decide) (Nat.coprime_one_left _))).2
  rw [Nat.cast_one,div_one] at h2 h3
  have h4 : stat n 1 0 z.U - stat n 1 0 (out R s) ≤ stat n 1 0 z.D := by
    unfold stat
    rw [← sum_sub_distrib]
    exact sum_le_sum fun x _ => by simp only [Nat.modEq_one,if_true]; exact z.gap x
  rw [stat_total] at h4
  linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) n)]

def keep (m p : ℕ) := decide (m.Coprime p)
def remove (s : Bands) (m : ℕ) := s.map fun B => {B with ps := B.ps.filter (keep m)}
@[simp] theorem mods_remove : mods (remove s m) = (mods s).filter (keep m) := by
  induction s with
  | nil => rfl
  | cons B s ih =>
    simp only [remove,List.map_cons,mods_cons,List.filter_append] at *
    rw [ih]

theorem load_filter (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) (L : List ℕ) (g : ℕ → Bool) :
    load f (L.filter g) ≤ load f L := by
  refine (List.filter_sublist.map f).sum_le_sum ?_
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  exact hf p

theorem Valid.remove_mod (h : Valid R s) (m : ℕ) : Valid R (remove s m) := by
  constructor
  · rw [mods_remove]
    exact fun p hp => h.prime p (List.mem_filter.mp hp).1
  · rw [mods_remove]; exact h.once.filter _
  · rw [mods_remove]
    exact fun p hp => h.residues p (List.mem_filter.mp hp).1
  · intro i hi
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hi
    exact ⟨fun p hp => (h.band B hB).1 p (List.mem_filter.mp hp).1,
      (mul_le_mul_of_nonneg_left (load_filter (frac R) (fun _ => by unfold frac; positivity)
        B.ps (keep m)) (by norm_num : (0:ℝ) ≤ 4)).trans (h.band B hB).2⟩

theorem expense_remove (s : Bands) (R : Rules) (m : ℕ) :
    expense R (remove s m) ≤ expense R s := by
  induction s with
  | nil => exact le_rfl
  | cons B s ih =>
    change expense R ({B with ps := B.ps.filter (keep m)} :: remove s m) ≤ _
    rw [expense_cons,expense_cons]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      ih (expense_pos _ _).le (mul_nonneg (by norm_num) (B.work_pos R).le)
    exact pow_le_pow_left₀ (zero_le_one.trans (cost_one _ _))
      (add_le_add_right (load_filter (fun p => ((R p).card:ℝ)) (fun _ => Nat.cast_nonneg _)
        B.ps (keep m)) 1) _

theorem valid_frac (h : Valid R s) : ∀ p ∈ mods s, 0 ≤ frac R p ∧ frac R p ≤ 1/2 := by
  intro p hp
  obtain ⟨L,hL,hp⟩ := List.mem_flatten.mp hp
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hL
  exact Band.probs (h.band B hB) _ hp

theorem filter_mass {L : List ℕ} {f : ℕ → ℝ} (h : ∀ p ∈ L, 0 ≤ f p ∧ f p ≤ 1/2)
    (g : ℕ → Bool) : avoid f (L.filter g) ≤
      (2:ℝ)^(L.filter (fun p => !(g p))).length * avoid f L := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.forall_mem_cons] at h
    have hp : 0 ≤ 1-f p := by linarith [h.1]
    have he := ih h.2
    cases hg : g p with
    | true =>
      simp only [List.filter_cons,hg,Bool.not_true,if_true,Bool.false_eq_true,if_false,avoid_cons]
      exact (mul_le_mul_of_nonneg_left he hp).trans_eq (by ring)
    | false =>
      simp only [List.filter_cons,hg,Bool.not_false,if_true,Bool.false_eq_true,if_false,
        avoid_cons,List.length_cons,pow_succ]
      refine he.trans ?_
      have ht := (lower_prod h.2).trans' (exp_pos _).le
      have h1 := mul_le_mul_of_nonneg_right (show 1 ≤ 2*(1-f p) by linarith [h.1])
        (mul_nonneg (show 0 ≤ (2:ℝ)^(L.filter (fun p => !(g p))).length by positivity) ht)
      linarith

theorem mass_remove (h : Valid R s) (hm : 0 < m) :
    mass R (remove s m) ≤ (2:ℝ)^m.primeFactors.card * mass R s := by
  let T := (mods s).filter (fun p => !(keep m p))
  have ht : T.toFinset ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨h1,h2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    have hpr := h.prime p h1
    have hn : ¬m.Coprime p := by simpa [keep] using h2
    exact Nat.mem_primeFactors.mpr ⟨hpr,by_contra fun hd =>
        hn (hpr.coprime_iff_not_dvd.mpr hd).symm,hm.ne'⟩
  have hh : T.length ≤ m.primeFactors.card := by
    rw [← List.toFinset_card_of_nodup (show T.Nodup from h.once.filter _)]
    exact card_le_card ht
  rw [mass,mods_remove]
  exact (filter_mass (valid_frac h) (keep m)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hh) h.mass_pos.le)

theorem upper_all (h : Valid R s) (hs : loss s ≤ 1/4) (hm : 0 < m) (n a : ℕ) :
    classCount (survivors n R s) m a ≤
      (n:ℝ)/m * (2 * (2^m.primeFactors.card * mass R s)) + expense R s := by
  have hcop : m.Coprime (mods (remove s m)).prod := by
    rw [mods_remove]
    exact Nat.coprime_list_prod_right_iff.mpr fun p hp => by
      simpa [keep] using (List.mem_filter.mp hp).2
  have hl : loss (remove s m) = loss s := by simp [loss,remove,Function.comp_def,Band.eps]
  have hz : survivors n R s ⊆ survivors n R (remove s m) := by
    intro x hx
    obtain ⟨hh,ht⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hh,fun p hp => ht p (by
      rw [mods_remove] at hp; exact (List.mem_filter.mp hp).1)⟩
  have h₁ := upper_class (h.remove_mod m) (hl ▸ hs) hm hcop n a
  have h₂ : classCount (survivors n R s) m a ≤ classCount (survivors n R (remove s m)) m a :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hz))
  exact h₂.trans (h₁.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mass_remove h hm) (by norm_num)) (by positivity))
    (expense_remove s R m)))

/-- Uniform counting estimate, with error in the units of a probability.
    All subsequent uses of the sieve may share this finite interface. -/
structure Residues (S : Finset ℕ) (err : ℝ) : Prop where
  nonempty : S.Nonempty
  estimate : ∀ m a : ℕ, 0 < m → classCount S m a ≤
    (4 * (2:ℝ)^m.primeFactors.card / m + err) * S.card

theorem finite_sieve (h : Valid R s) (hs : loss s ≤ 1/4)
    (he : 8*expense R s ≤ n*mass R s) {err : ℝ} (h0 : 0 ≤ err)
    (herr : 2*expense R s ≤ err * (n*mass R s)) :
    n*mass R s ≤ 2*(survivors n R s).card ∧ Residues (survivors n R s) err := by
  have hd := lower_total h hs he
  have hpos : (0:ℝ) < (survivors n R s).card := by linarith [expense_pos R s]
  refine ⟨hd,card_pos.mp (by exact_mod_cast hpos),?_⟩
  intro m a hm
  refine (upper_all h hs hm n a).trans ?_
  have hE := mul_le_mul_of_nonneg_left hd h0
  have hM := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 2 * (2:ℝ)^m.primeFactors.card / m by positivity)
  rw [add_mul]
  apply add_le_add _ (by linarith)
  convert hM using 1 <;> ring
end
end E257.Sieve
end

/- PrimeBand257 -/
section
namespace E257.Sieve
noncomputable section
open Real Finset

theorem divisor_logs {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (n : ℕ) (hn : 0 < n) :
    ∑ p ∈ P, (if p ∣ n then log p else 0) ≤ log n := by
  rw [← sum_filter]
  have hs : P.filter (· ∣ n) ⊆ n.primeFactors :=
    fun p h => Nat.mem_primeFactors.mpr ⟨hp p (mem_filter.mp h).1,(mem_filter.mp h).2, hn.ne'⟩
  refine (sum_le_sum_of_subset_of_nonneg hs ?_).trans ?_
  · intro p h _
    exact log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp h).1.one_lt.le)
  · have hpos : ∀ p ∈ n.primeFactors, 0 < (p:ℝ) := fun p h => by
      exact_mod_cast (Nat.mem_primeFactors.mp h).1.pos
    rw [← Real.log_prod (fun p h => (hpos p h).ne')]
    apply log_le_log (prod_pos hpos)
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem weighted_primes {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {n : ℕ} (hn : 0 < n) (hs : ∀ p ∈ P, p ≤ n) :
    ∑ p ∈ P, log p / p ≤ 2*log n := by
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  have h := sum_le_sum (s:=range n) (fun i hi => (divisor_logs hp (i+1) (by omega)).trans
    (log_le_log (by positivity) (show ((i+1:ℕ):ℝ) ≤ n by exact_mod_cast mem_range.mp hi)))
  rw [sum_comm,sum_const,card_range,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ h0
  rw [mul_sum,← mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun p hP => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples]
  have pp := hp p hP
  have qp : 0 < n / p := Nat.div_pos (hs p hP) pp.pos
  have hh : (n:ℝ) ≤ (2:ℝ)*↑(n/p)*p := by
    have hl := Nat.mul_le_mul_left p (show 1 ≤ n/p from qp)
    have hx := Nat.mod_lt n pp.pos
    have hy := Nat.mod_add_div n p
    have hz : n ≤ 2*(n/p)*p := by rw [mul_assoc,mul_comm (n/p)]; omega
    exact_mod_cast hz
  have hlog := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast pp.one_lt.le)
  have hh' := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (show (0:ℝ) < p by exact_mod_cast pp.pos)).mpr hh) hlog
  convert hh' using 1 <;> ring

theorem prime_band_bound {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : x ≤ 16*y)
    (hs : ∀ p ∈ P, exp y < p ∧ (p:ℝ) ≤ exp x) :
    ∑ p ∈ P, (1:ℝ)/p ≤ 32 := by
  let n := ⌊exp x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using Real.one_le_exp hx.le)
  have ht := weighted_primes hp hn (fun p h => Nat.le_floor (hs p h).2)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlog : log n ≤ x := Real.log_le_iff_le_exp hn' |>.mpr (Nat.floor_le (exp_pos x).le)
  apply le_of_mul_le_mul_left _ hy
  rw [mul_sum]
  refine le_trans (b:=∑ p ∈ P, log p / p) ?_ (by linarith)
  refine sum_le_sum fun p h => ?_
  have hh : y < log p := (Real.lt_log_iff_exp_lt (by exact_mod_cast (hp p h).pos)).mpr (hs p h).1
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right hh.le (by positivity)

theorem total_weight {P : Finset ℕ} {R : Rules} {F : ℕ → ℝ} {D : ℝ}
    (hr : ∀ p ∈ P, ((R p).card:ℝ) ≤ D) (hf : ∀ p ∈ P, 0 ≤ F p) :
    load (fun p => ((R p).card:ℝ) * F p) P.toList ≤ D * ∑ p ∈ P, F p := by
  rw [load,Finset.sum_map_toList,mul_sum]
  exact sum_le_sum (fun p hp => mul_le_mul_of_nonneg_right (hr p hp) (hf p hp))

theorem band_load {P : Finset ℕ} {R : Rules} {D : ℝ} (hd : 0 ≤ D)
    (hr : ∀ p ∈ P, ((R p).card:ℝ) ≤ D)
    (hprime : ∑ p ∈ P, (1:ℝ)/p ≤ 32) : load (frac R) P.toList ≤ 32*D := by
  have h := total_weight (F:=fun p => (1:ℝ)/p) hr (fun _ _ => by positivity)
  rw [show frac R = (fun p => ((R p).card:ℝ)*(1/p)) by ext; simp [frac,div_eq_mul_inv]]
  exact h.trans (by rw [mul_comm (32:ℝ)]; exact mul_le_mul_of_nonneg_left hprime hd)

theorem band_cost {P : Finset ℕ} {R : Rules} {D x : ℝ} (hd : 0 ≤ D)
    (hr : ∀ p ∈ P, ((R p).card:ℝ) ≤ D)
    (hp : ∀ p ∈ P, p > 0 ∧ (p:ℝ) ≤ exp x) :
    cost R P.toList ≤ 1+D*exp x := by
  have h := total_weight (F:=fun _ => 1) hr (fun _ _ => zero_le_one)
  simp only [mul_one,sum_const,nsmul_eq_mul] at h
  have hs : P ⊆ Icc 1 ⌊exp x⌋₊ :=
    fun p hP => mem_Icc.mpr ⟨(hp p hP).1,Nat.le_floor (hp p hP).2⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact add_le_add_right (h.trans (mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr hc).trans (Nat.floor_le (exp_pos _).le)) hd)) _
end
end E257.Sieve
end

/- BandScale257 -/
section
namespace E257.Sieve
noncomputable section
open Real Finset

def divisor (J k : ℕ) : ℝ :=
  if k < J then (k:ℝ)^4 else (J:ℝ)^4*2^(k-J)

def reserve (J k : ℕ) : ℝ :=
  if k < J then 2/(k:ℝ)+4/(J:ℝ)^3
  else (2*↑(k-J)+4)/((J:ℝ)^3 * 2^(k-J))

def cut (T : ℝ) (N J k : ℕ) : ℝ := T / (200000 * N * divisor J k)
def Z (T : ℝ) (N J k : ℕ) := exp (cut T N J k)

variable {T : ℝ} {N J k : ℕ}

theorem divisor_low (h : k ≤ J) : divisor J k = (k:ℝ)^4 := by
  rcases h.eq_or_lt with rfl|h'
  · simp [divisor]
  · simp [divisor,h']

theorem divisor_pos (hJ : 0 < J) (hk : 0 < k) : 0 < divisor J k := by
  unfold divisor; split <;> positivity

theorem divisor_step (hk : 0 < k) :
    divisor J k ≤ divisor J (k+1) ∧ divisor J (k+1) ≤ 16 * divisor J k := by
  by_cases h : k < J
  · rw [divisor_low h.le,divisor_low h]
    push_cast
    have ht : (1:ℝ) ≤ k := by exact_mod_cast hk
    constructor
    · gcongr; linarith
    · rw [show 16*(k:ℝ)^4 = (2*k)^4 by ring]
      gcongr; linarith
  · rw [divisor,divisor,if_neg h,if_neg (show ¬ k+1 < J by omega),
        show k+1-J=k-J+1 by omega,pow_succ (2:ℝ)]
    constructor <;> linarith [show 0 ≤ (J:ℝ)^4 * 2^(k-J) by positivity]

theorem cut_pos (ht : 0 < T) (hn : 0 < N) (hJ : 0 < J) (hk : 0 < k) :
    0 < cut T N J k := by
  have h := divisor_pos hJ hk
  unfold cut; positivity

theorem cut_step (ht : 0 < T) (hn : 0 < N) (hJ : 0 < J) (hk : 0 < k) :
    cut T N J (k+1) ≤ cut T N J k ∧ cut T N J k ≤ 16*cut T N J (k+1) := by
  have h := divisor_pos hJ hk
  have h' := divisor_pos hJ (Nat.succ_pos k)
  obtain ⟨u,v⟩ := divisor_step (J:=J) hk
  unfold cut
  constructor
  · exact div_le_div_of_nonneg_left ht.le (by positivity) (by gcongr)
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_left v (show 0 ≤ T*(200000*N) by positivity) using 1 <;> ring

theorem Z_anti (ht : 0 < T) (hn : 0 < N) (hJ : 0 < J) {j : ℕ}
    (hj : 0 < j) (hjk : j ≤ k) : Z T N J k ≤ Z T N J j := by
  induction k,hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih => exact (exp_le_exp.mpr (cut_step ht hn hJ (hj.trans_le h)).1).trans ih

theorem reserve_nn (J k : ℕ) : 0 ≤ reserve J k := by unfold reserve; split <;> positivity

theorem reserve_le (hk : 0 < k) (h : k ≤ J) : reserve J k ≤ 2/(k:ℝ)+4/(J:ℝ)^3 := by
  rcases h.eq_or_lt with rfl|h'
  · simp [reserve]; positivity
  · simp [reserve,h']

theorem reserve_start (hJ : 0 < J) : reserve J 1 ≤ 6 := by
  have h1 : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have h2 := one_le_pow₀ h1 (n:=3)
  have hh : 4/(J:ℝ)^3 ≤ 4 := div_le_self (by norm_num) h2
  have h := reserve_le (k:=1) (by decide) hJ
  push_cast at h; linarith

/-- Telescoping payment for all the prime cutoffs including the geometric tail. -/
theorem reserve_step (hJ : 0 < J) (hk : 0 < k) :
    (k:ℝ) / divisor J k + reserve J (k+1) ≤ reserve J k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  by_cases h : k < J
  · refine (add_le_add_right (reserve_le (Nat.succ_pos _) h) _).trans ?_
    rw [divisor_low h.le,reserve,if_pos h]
    push_cast
    rw [← add_assoc,add_le_add_iff_right]
    field_simp
    nlinarith
  · simp only [divisor,reserve,if_neg h,if_neg (show ¬k+1 < J by omega),
        show k+1-J=k-J+1 by omega,pow_succ (2:ℝ)]
    rw [Nat.cast_add,Nat.cast_one]
    have h2 : (k:ℝ) = ↑(k-J)+(J:ℝ) := by exact_mod_cast (Nat.sub_add_cancel (by omega)).symm
    field_simp
    nlinarith [show (0:ℝ) ≤ ↑(k-J) by positivity]

theorem cutoff_budget (ht : 0 < T) (hn : 0 < N) (hJ : 0 < J) (hk : 0 < k) :
    (1025:ℝ) * N * k * cut T N J k + (1025*T/200000) * reserve J (k+1)
      ≤ (1025*T/200000) * reserve J k := by
  have hp := divisor_pos hJ hk
  convert mul_le_mul_of_nonneg_left (reserve_step hJ hk)
    (show (0:ℝ) ≤ 1025*T/200000 by positivity) using 1
  unfold cut
  field_simp
end
end E257.Sieve
end

/- BandChain257 -/
section
namespace E257.Sieve
open Finset Real
noncomputable section

def pool (T : ℝ) (N J k : ℕ) : Finset ℕ :=
  (Icc 1 ⌊Z T N J k⌋₊).filter fun p => p.Prime ∧ Z T N J (k+1) < p

def block (T : ℝ) (N J k : ℕ) : Band :=
  ⟨(pool T N J k).toList, 512*N*k, k+6⟩

def chain (T : ℝ) (N J : ℕ) : ℕ → ℕ → Bands
  | _,0 => []
  | k,l+1 => block T N J k :: chain T N J (k+1) l

def Admiss (T : ℝ) (N J : ℕ) (R : Rules) :=
  ∀ k : ℕ, 0 < k → k ≤ 2*J → ∀ p ∈ pool T N J k,
    R p ⊆ range p ∧ (R p).card * 2 ≤ p ∧ (R p).card ≤ N*k

variable {T : ℝ} {N J k p l : ℕ} {R : Rules}

theorem mem_pool :
    p ∈ pool T N J k ↔ p.Prime ∧ Z T N J (k+1) < p ∧ (p:ℝ) ≤ Z T N J k := by
  rw [pool,mem_filter,mem_Icc,Nat.le_floor_iff (show 0 ≤ Z T N J k from (exp_pos _).le)]
  exact ⟨fun ⟨⟨_,hu⟩,hp,hl⟩ => ⟨hp,hl,hu⟩,
    fun ⟨hp,hl,hu⟩ => ⟨⟨hp.pos,hu⟩,hp,hl⟩⟩

@[simp] theorem mem_block : p ∈ (block T N J k).ps ↔ p ∈ pool T N J k :=
  by simp [block]
theorem chain_mem (ht : 0 < T) (hn : 0 < N) (hJ : 0 < J) (hk : 0 < k) :
    p ∈ mods (chain T N J k l) ↔ p.Prime ∧ Z T N J (k+l) < p ∧ (p:ℝ) ≤ Z T N J k := by
  induction l generalizing k with
  | zero =>
    simp only [chain,mods,List.map_nil,List.flatten_nil,List.not_mem_nil,add_zero]
    exact iff_of_false id (fun h => not_lt_of_ge h.2.2 h.2.1)
  | succ l ih =>
    rw [chain,mods_cons,List.mem_append,mem_block,mem_pool,ih (by omega),
      show k+1+l=k+(l+1) by omega]
    have h1 := Z_anti ht hn hJ hk (Nat.le_succ k)
    have h2 := Z_anti ht hn hJ (Nat.succ_pos k) (show k+1 ≤ k+(l+1) by omega)
    constructor
    · rintro (⟨hp,hl,hu⟩|⟨hp,hl,hu⟩)
      · exact ⟨hp,h2.trans_lt hl,hu⟩
      · exact ⟨hp,hl,hu.trans h1⟩
    · rintro ⟨hp,hl,hu⟩
      rcases lt_or_ge (Z T N J (k+1)) (p:ℝ) with h|h
      · exact Or.inl ⟨hp,h,hu⟩
      · exact Or.inr ⟨hp,hl,h⟩

theorem Admiss.load_le (hr : Admiss T N J R) (ht : 0 < T) (hn : 0 < N)
    (hJ : 0 < J) (hk : 0 < k) (hu : k ≤ 2*J) :
    load (frac R) (block T N J k).ps ≤ 32 * ((N:ℝ)*k) := by
  apply band_load (by positivity)
  · intro p hp
    exact_mod_cast (hr k hk hu p hp).2.2
  exact prime_band_bound (fun _ h => (mem_pool.mp h).1)
    (cut_pos ht hn hJ hk) (cut_pos ht hn hJ (Nat.succ_pos k))
    (cut_step ht hn hJ hk).2 (fun _ h => (mem_pool.mp h).2)

theorem Admiss.block_valid (hr : Admiss T N J R) (ht : 0 < T) (hn : 0 < N)
    (hJ : 0 < J) (hk : 0 < k) (hu : k ≤ 2*J) : (block T N J k).valid R := by
  refine ⟨fun p hp => (hr k hk hu p (mem_block.mp hp)).2.1,?_⟩
  have h := hr.load_le ht hn hJ hk hu
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hh : (k:ℝ) ≤ N*k := by exact_mod_cast Nat.le_mul_of_pos_left k hn
  simp only [block,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] at *
  linarith

theorem Admiss.chain_valid (hr : Admiss T N J R) (ht : 0 < T) (hn : 0 < N)
    (hJ : 0 < J) (hk : 0 < k) (hu : k+l ≤ 2*J+1) :
    Valid R (chain T N J k l) := by
  induction l generalizing k with
  | zero =>
    rw [chain]
    exact ⟨by simp [mods],by simp [mods],by simp [mods],by simp⟩
  | succ l ih =>
    have hy : k ≤ 2*J := by omega
    have h := ih (k:=k+1) (by omega) (by omega)
    constructor
    · exact fun p hp => ((chain_mem ht hn hJ hk).mp hp).1
    · rw [chain,mods_cons,List.nodup_append]
      refine ⟨Finset.nodup_toList _,h.once,?_⟩
      intro p hp q hq he
      have h1 := (mem_pool.mp (mem_block.mp hp)).2.1
      have h2 := ((chain_mem ht hn hJ (Nat.succ_pos k)).mp hq).2.2
      exact not_lt_of_ge h2 (he ▸ h1)
    · rw [chain,mods_cons]
      intro p hp
      rcases List.mem_append.mp hp with hp|hp
      · exact (hr k hk hy p (mem_block.mp hp)).1
      · exact h.residues p hp
    · rw [chain]
      exact List.forall_mem_cons.mpr ⟨hr.block_valid ht hn hJ hk hy,h.band⟩

theorem chain_loss (T : ℝ) (N J k l : ℕ) :
    loss (chain T N J k l) ≤ 4/(2:ℝ)^(k+6) := by
  induction l generalizing k with
  | zero =>
    change (0:ℝ) ≤ _
    positivity
  | succ l ih =>
    rw [chain,loss_cons]
    refine (add_le_add_right (ih (k+1)) _).trans ?_
    rw [Band.eps,show (block T N J k).precision = k+6 by rfl,
        show k+1+6=k+6+1 by omega,pow_succ (2:ℝ) (k+6)]
    field_simp
    norm_num
end
end E257.Sieve
end

/- BandBudget257 -/
section
namespace E257.Sieve
open Finset Real
noncomputable section
variable {T : ℝ} {N J k l : ℕ} {R : Rules}

def charge (N J : ℕ) : ℝ := 2000*(2*(N:ℝ)*J)^2

theorem charge_le (hn : 0 < N) (hJ : 0 < J) (hu : k ≤ 2*J) :
    64*((N:ℝ)*k) ≤ charge N J ∧ 3+1025*((N:ℝ)*k)^2 ≤ charge N J := by
  have hk : (k:ℝ) ≤ 2*J := by exact_mod_cast hu
  have h0 : (1:ℝ) ≤ 2*N*J := by exact_mod_cast (show 1 ≤ 2*N*J from
    Nat.mul_pos (Nat.mul_pos (by decide) hn) hJ)
  have h1 : (N:ℝ)*k ≤ 2*N*J := by nlinarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) N)]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  unfold charge
  constructor <;> nlinarith

theorem Admiss.work_le (hr : Admiss T N J R) (ht : 0 < T) (hn : 0 < N)
    (hJ : 0 < J) (hk : 0 < k) (hu : k ≤ 2*J) :
    3*(block T N J k).work R ≤ exp (charge N J + 1025*N*k*cut T N J k) := by
  let D : ℝ := N*k
  let x := cut T N J k
  let B := block T N J k
  have hd : 1 ≤ D := by unfold D; exact_mod_cast (show 1 ≤ N*k from Nat.mul_pos hn hk)
  have hx := cut_pos ht hn hJ hk
  have hc : cost R B.ps ≤ exp (D+x) := by
    have ha : ∀ p ∈ pool T N J k, ((R p).card : ℝ) ≤ D := fun p hp => by
      unfold D; exact_mod_cast (hr k hk hu p hp).2.2
    refine (band_cost (zero_le_one.trans hd) ha
      (fun _ h => ⟨(mem_pool.mp h).1.pos,(mem_pool.mp h).2.2⟩)).trans ?_
    rw [Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp D) (exp_pos _).le)
    have h1 : 1 ≤ exp x := Real.one_le_exp hx.le
    linarith
  have hpow := pow_le_pow_left₀ (zero_le_one.trans (cost_one R B.ps)) hc (2*B.order+1)
  rw [← Real.exp_nat_mul] at hpow
  have h3 : 3 ≤ exp 3 := by linarith [add_one_le_exp 3]
  refine (mul_le_mul h3 hpow (B.work_pos R).le (exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have ha : ((2*B.order+1:ℕ):ℝ) ≤ 1025*D := by
    simp only [B,block,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    unfold D at *
    linarith
  have h1 := mul_le_mul_of_nonneg_right ha (show 0 ≤ D+x by change 0 ≤ D + cut T N J k; linarith)
  unfold D x at *
  linarith [(charge_le hn hJ hu).2]

theorem Admiss.estimates (hr : Admiss T N J R) (ht : 0 < T) (hn : 0 < N)
    (hJ : 0 < J) (hk : 0 < k) (hu : k+l ≤ 2*J+1) :
    exp (-(l:ℝ)*charge N J) ≤ mass R (chain T N J k l) ∧
    expense R (chain T N J k l) ≤ exp (l*charge N J + (1025*T/200000)*reserve J k) := by
  induction l generalizing k with
  | zero =>
    simp only [chain,Nat.cast_zero,neg_zero,zero_mul,zero_add,Real.exp_zero]
    refine ⟨le_rfl,?_⟩
    exact Real.one_le_exp (mul_nonneg (by positivity) (reserve_nn J k))
  | succ l ih =>
    have hy : k ≤ 2*J := by omega
    obtain ⟨hv,he⟩ := ih (k:=k+1) (by omega) (by omega)
    rw [chain,mass_cons,expense_cons]
    push_cast
    constructor
    · have hm : exp (-charge N J) ≤ (block T N J k).dens R := by
        refine le_trans (Real.exp_le_exp.mpr ?_) (lower_prod
          (Band.probs (hr.block_valid ht hn hJ hk hy)))
        linarith [(charge_le hn hJ hy).1,hr.load_le ht hn hJ hk hy]
      rw [show -((l:ℝ)+1)*charge N J = -charge N J + -(l:ℝ)*charge N J by ring,Real.exp_add]
      exact mul_le_mul hm hv (exp_pos _).le ((exp_pos _).le.trans hm)
    · refine (mul_le_mul (hr.work_le ht hn hJ hk hy) he (expense_pos _ _).le
        (exp_pos _).le).trans ?_
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith [cutoff_budget ht hn hJ hk]

def bands (T : ℝ) (N J : ℕ) := chain T N J 1 (2*J)

def Room (T : ℝ) (N J : ℕ) := 1000000*(N:ℝ)^2 * (J:ℝ)^3 ≤ T

theorem Room.big (h : Room T N J) (hn : 0 < N) (hJ : 0 < J) : 100 ≤ T := by
  have h1 : (1:ℝ) ≤ (N:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hn)
  have h2 : (1:ℝ) ≤ (J:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hJ)
  unfold Room at h
  linarith [mul_le_mul h1 h2 zero_le_one (by positivity)]

theorem Admiss.bounds (hr : Admiss T N J R) (hn : 0 < N) (hJ : 0 < J) (h : Room T N J) :
    exp (-T/50) ≤ mass R (bands T N J) ∧ expense R (bands T N J) ≤ exp (T/10) := by
  have ht : 0 < T := by linarith [h.big hn hJ]
  obtain ⟨hv,he⟩ := hr.estimates (l:=2*J) ht hn hJ (show 0<1 by decide) (by omega)
  refine ⟨le_trans (Real.exp_le_exp.mpr ?_) hv, he.trans (Real.exp_le_exp.mpr ?_)⟩
  · unfold Room at h
    unfold charge
    push_cast
    linarith
  · unfold Room at h
    unfold charge
    push_cast
    linarith [mul_le_mul_of_nonneg_left (reserve_start hJ) ht.le]

/-- Lemma 3(i), finite version. Set T = log P. The sufficient condition
    Room follows uniformly from N ≤ T^(1/10), J = ceil(100 log T)
    for all sufficiently large T. -/
theorem residue_sieve (hr : Admiss T N J R) (hn : 0 < N) (hJ : 0 < J)
    (h : Room T N J) {n : ℕ} (hlen : exp (98*T/100) ≤ n) :
    n*mass R (bands T N J) ≤ 2*(survivors n R (bands T N J)).card ∧
    Residues (survivors n R (bands T N J)) (exp (-3*T/4)) := by
  have h100 := h.big hn hJ
  have ht : 0 < T := by linarith
  have hv : Valid R (bands T N J) := hr.chain_valid ht hn hJ (by decide) (by omega)
  have hl : loss (bands T N J) ≤ 1/4 := (chain_loss T N J 1 (2*J)).trans (by norm_num)
  obtain ⟨hm,he⟩ := hr.bounds hn hJ h
  have hmain : exp (96*T/100) ≤ n*mass R (bands T N J) := by
    rw [show 96*T/100 = 98*T/100 + -T/50 by ring,Real.exp_add]
    exact mul_le_mul hlen hm (exp_pos _).le (Nat.cast_nonneg _)
  have h8 : 8*expense R (bands T N J) ≤ exp (-3*T/4) * (n*mass R (bands T N J)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmain (exp_pos _).le)
    have h1 : 8 ≤ exp (T/10) := by linarith [add_one_le_exp (T/10)]
    refine (mul_le_mul h1 he (expense_pos _ _).le (exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith
  have h8' := h8.trans (mul_le_of_le_one_left
    ((exp_pos _).le.trans hmain) (Real.exp_le_one_iff.mpr (by linarith)))
  obtain ⟨hx,hy⟩ := finite_sieve hv hl h8' (exp_pos (-3*T/4)).le
    (by linarith [expense_pos R (bands T N J)])
  exact ⟨hx,hy⟩
end
end E257.Sieve
end

/- SieveUniform257 -/
section
namespace E257.Sieve
open Finset Real Filter
noncomputable section
def depth (T : ℝ) := ⌈100 * log T⌉₊

variable {T P ε : ℝ} {N J k p n : ℕ} {R : Rules}

theorem depth_pos (ht : 1 < T) : 0 < depth T :=
  Nat.ceil_pos.mpr (mul_pos (by norm_num) (log_pos ht))

theorem last_cut (ht : 1 < T) (hn : 0 < N) (hJ : J = depth T) :
    Z T N J (1+2*J) < 2 := by
  have hJ0 : 0 < J := hJ ▸ depth_pos ht
  have hJ1 : 100 * log T ≤ J := hJ ▸ Nat.le_ceil _
  have h0 := zero_lt_one.trans ht
  have hT : T ≤ (2:ℝ)^J := by
    have hl : log T ≤ (J:ℝ)*(1/2) := by linarith [log_pos ht]
    calc
      T = exp (log T) := (exp_log h0).symm
      _ ≤ exp ((J:ℝ)*(1/2)) := exp_le_exp.mpr hl
      _ ≤ _ := by rw [exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le exp_half_le_two _
  have h2 : T ≤ divisor J (1+2*J) := by
    rw [divisor,if_neg (by omega)]
    exact hT.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show J ≤ 1+2*J-J by omega)).trans (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by exact_mod_cast hJ0))))
  refine lt_of_lt_of_le (exp_lt_exp.mpr ?_) exp_half_le_two
  unfold cut
  apply (div_lt_iff₀ (mul_pos (by positivity) (h0.trans_le h2))).mpr
  have hh := le_mul_of_one_le_left (h0.trans_le h2).le (show (1:ℝ) ≤ N by exact_mod_cast hn)
  linarith

theorem covered (ht : 1 < T) (hn : 0 < N) (hp : p.Prime)
    (hz : (p:ℝ) ≤ Z T N (depth T) 1) : p ∈ mods (bands T N (depth T)) :=
  (chain_mem (zero_lt_one.trans ht) hn (depth_pos ht) (show 0 < 1 by decide)).mpr
    ⟨hp,(last_cut ht hn rfl).trans_le (by exact_mod_cast hp.two_le), hz⟩

theorem regular (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, 1 < T ∧ ∀ N : ℕ, 0 < N → (N:ℝ) ≤ T^((1:ℝ)/10) →
      Room T N (depth T) ∧ 2*(depth T:ℝ)*charge N (depth T)+1 ≤ ε*T := by
  let a : ℝ := 1/10
  have ha : 0 < a := by unfold a; norm_num
  have hl := (isLittleO_log_rpow_atTop ha).def (show (0:ℝ) < 1 by norm_num)
  have ht := tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [hl,eventually_gt_atTop (1:ℝ),
    ht.eventually (eventually_ge_atTop (1000000*(101:ℝ)^3)),
    ht.eventually (eventually_ge_atTop ((16000*(101:ℝ)^3+1)/ε))] with T hlog hT h1 h2
  refine ⟨hT,?_⟩
  intro N _ hn
  change 1000000*(101:ℝ)^3 ≤ T^((1:ℝ)/2) at h1
  change (16000*(101:ℝ)^3+1)/ε ≤ T^((1:ℝ)/2) at h2
  have h0 := zero_lt_one.trans hT
  have hu := Real.one_le_rpow hT.le ha.le
  have hs := Real.one_le_rpow hT.le (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [Real.norm_of_nonneg (log_pos hT).le,Real.norm_of_nonneg (by positivity),one_mul] at hlog
  have hj : (depth T:ℝ) ≤ 101*T^a := by
    unfold depth
    linarith [Nat.ceil_lt_add_one (show (0:ℝ) ≤ 100*log T from
      mul_nonneg (by norm_num) (log_pos hT).le)]
  have hd : (N:ℝ)^2 * (depth T:ℝ)^3 ≤ 101^3 * T^((1:ℝ)/2) := by
    calc
      _ ≤ (T^a)^2 * (101*T^a)^3 := by change (N:ℝ) ≤ T^a at hn; gcongr
      _ = 101^3 * (T^a)^5 := by ring
      _ = _ := by rw [← Real.rpow_mul_natCast h0.le]; unfold a; norm_num
  have hs2 : T^((1:ℝ)/2)*T^((1:ℝ)/2) = T := by
    rw [← Real.rpow_add h0,show (1:ℝ)/2+1/2=1 by norm_num,Real.rpow_one]
  have ha1 := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hs)
  have ha2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp h2) (zero_le_one.trans hs)
  rw [hs2] at ha1
  rw [mul_right_comm _ ε,hs2] at ha2
  unfold Room charge
  constructor <;> linarith

/-- Uniform band sieve at scale P. The interval index is the offset
    from its left endpoint. Each rule consists of forbidden offsets. -/
theorem uniform_sieve (hε : 0 < ε) :
    ∀ᶠ P : ℝ in atTop, ∀ (N n : ℕ) (R : Rules), 0 < N →
      (N:ℝ) ≤ (log P)^((1:ℝ)/10) → P^((98:ℝ)/100) ≤ (n:ℝ) →
      Admiss (log P) N (depth (log P)) R →
      let S := survivors n R (bands (log P) N (depth (log P)))
      (n:ℝ)*P^(-ε) ≤ S.card ∧ Residues S (P^((-3:ℝ)/4)) := by
  filter_upwards [tendsto_log_atTop.eventually (regular hε),
    eventually_gt_atTop (0:ℝ)] with P h hp
  intro N n R hn hN hlen had S
  let T := log P
  let J := depth T
  obtain ⟨hr,hsmall⟩ := h.2 N hn hN
  have ht := zero_lt_one.trans h.1
  have hj := depth_pos h.1
  have hlen' : exp (98*T/100) ≤ (n:ℝ) := by
    rw [Real.rpow_def_of_pos hp] at hlen
    convert hlen using 2; unfold T; ring
  obtain ⟨hc,he⟩ := residue_sieve had hn hj hr hlen'
  refine ⟨?_,?_⟩
  · have hv := (had.estimates (k:=1) (l:=2*J) ht hn hj (by decide) (by unfold J T; omega)).1
    have h2 : 2 * P^(-ε) ≤ mass R (bands T N J) := by
      refine le_trans ?_ hv
      rw [Real.rpow_def_of_pos hp]
      have h21 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      refine (mul_le_mul_of_nonneg_right h21 (exp_pos _).le).trans ?_
      rw [← Real.exp_add,Real.exp_le_exp]
      push_cast
      unfold J T
      linarith
    change (n:ℝ)*mass R (bands T N J) ≤ 2*(S.card:ℝ) at hc
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) n)]
  · rw [Real.rpow_def_of_pos hp,show log P * (-3 / 4) = -3 * log P / 4 by ring]
    exact he
end
end E257.Sieve
end

