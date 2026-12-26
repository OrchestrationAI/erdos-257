module

public import Proof257Part2

@[expose] public section

/- FinitePlan257 -/
section
namespace E257.Box
open Real Finset
open scoped Classical
noncomputable section
variable {K H s k Λ W₀ D M : ℕ}

theorem rad_room (hK : 1000 ≤ K) (hh : K+1 ≤ H) (hs : H*rad K (s+1) ≤ Λ)
    (hk : k ≤ s) (S : Finset ℕ) (hd : Fintype.card ↥S+1 ≤ K) :
    Room S K H (width K k) (rad K k) Λ := by
  let d := Fintype.card ↥S
  have h : K ≤ rad K k := rad_ge hK k
  have h0 : 1 ≤ rad K k := by omega
  have hd' := Under.one ((Nat.le_succ _).trans (hd.trans h))
  have hs' := rad_mono hK (Nat.succ_le_succ hk)
  rw [rad_eq K k] at hs'
  have hu : rad K (s+1) < Λ := by
    have hp : 0 < rad K (s+1) := lt_of_lt_of_le (by omega) (rad_ge hK _)
    exact lt_of_lt_of_le (by nlinarith : rad K (s+1) < H*rad K (s+1)) hs
  refine ⟨Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd),⟨?_,?_⟩,?_⟩
  · have h1 := (Under.one (hd.trans h)).mul ((rad_digit hK k).1.pow (places K))
    have h2 := h1.mono h0 (show 1+9*places K ≤ stepExp K by unfold stepExp; omega)
    exact_mod_cast lt_of_le_of_lt (le_trans h2 hs') hu
  · have h1 := ((Under.one (by omega : 8 ≤ rad K k)).mul hd').mul (rad_width hK k).1
    have h2 := h1.mono h0 (show 1+1+3 ≤ stepExp K by unfold stepExp; omega)
    exact_mod_cast le_trans h2 (hs'.trans hu.le)
  · have h1 := ((Under.one (by omega : 24 ≤ rad K k)).mul hd').mul (Under.one (le_refl (rad K k)))
    have h2 := h1.mono h0 (show 1+1+1 ≤ stepExp K by unfold stepExp; omega)
    have h3 := (Nat.mul_le_mul_left H (le_trans h2 hs')).trans hs
    have h4 : 8*Fintype.card ↥S*(3*H*rad K k) ≤ Λ := by linarith
    exact_mod_cast h4

theorem bound_pos (hk : 1000 ≤ K) (s D : ℕ) : 0 < bound K s D :=
  pow_pos (lt_of_lt_of_le (by omega) (rad_ge hk _)) _

theorem cap_floor (hW : 0 < W₀) (hM : 0 < M) (Λ s k : ℕ) :
    Λ ≤ cap Λ W₀ s M k := by
  have hp : 0 < expand s M := by unfold expand charge; positivity
  exact (Nat.le_mul_of_pos_right _ hW).trans (Nat.le_self_pow (by positivity) _)

theorem cap_step (hW : 0 < W₀) (hM : 0 < M) (hΛ : 1 < Λ)
    {n : ℕ} (hn : n ≤ M) :
    enlarge (cap Λ W₀ s M k) s n ≤ cap Λ W₀ s M (k+1) := by
  have hp : 0 < cap Λ W₀ s M k := lt_of_lt_of_le (by omega) (cap_floor hW hM _ _ _)
  rw [enlarge,heightAt,← pow_mul,show cap Λ W₀ s M (k+1) =
    cap Λ W₀ s M k ^ expand s M by rw [cap,pow_succ,pow_mul]; rfl]
  apply Nat.pow_le_pow_right hp
  unfold expand charge
  gcongr

structure Inputs (K H s Λ W₀ D : ℕ) : Prop where
  kmin : 1000 ≤ K
  large : K+1 ≤ H
  high : 8*(K+H+1) ≤ Λ
  slots : places K ≤ K
  room : H*rad K (s+1) ≤ Λ
  dimension : ∀ k ≤ s, (Branch.mono 1 k).card ≤ D
  dim_le : D ≤ K
  positive : 0 < W₀
  small : ∀ p : ℕ, p.Prime → p ≤ 2*bound K s D → p ∣ W₀
  admiss : ∀ A ≥ Λ, ∀ n, 0 < n → n ≤ bound K s D →
    1 < log (heightAt A s n) ∧ Sieve.Room (log (heightAt A s n)) n
      (Sieve.depth (log (heightAt A s n)))

def Inputs.plan (h : Inputs K H s Λ W₀ D) : Plan K H s Λ W₀ := by
  have hk := h.kmin
  have hh := h.high
  have hΛ : 1 < Λ := by omega
  have hp := bound_pos hk s D
  exact {
    amin := hΛ
    minK := by omega
    minH := h.large
    high := hh
    slots := h.slots.trans (by omega)
    M := bound K s D
    pos := hp
    small := h.small
    radii := rad K
    widths := width K
    caps := cap Λ W₀ s (bound K s D)
    init := by rw [cap,pow_zero,pow_one]; exact Nat.le_mul_of_pos_left _ (by omega)
    floor := fun k _ => cap_floor h.positive hp Λ s k
    room := fun k hks S hd => rad_room hk h.large h.room hks S
      ((hd.trans (h.dimension k hks)).trans h.dim_le)
    size := fun k hks S hd => rad_number S hk hks.le (hd.trans (h.dimension k hks.le))
    radial := fun k hks _ hd => rad_next hk h.slots
      ((hd.trans (h.dimension k hks.le)).trans h.dim_le) k
    scale := fun _ _ _ _ hn => cap_step h.positive hp hΛ hn
    admiss := h.admiss }
end
end E257.Box
end

/- LogPlaces257 -/
section
namespace E257.Box
open Finset Real Filter
open scoped Classical
noncomputable section
variable {K : ℕ} {γ ε : ℝ}

theorem clog_bound (hK : 1000 ≤ K) (hl : 1 ≤ log K) {n : ℕ} (hn : n ≤ 2*K+1) :
    (Nat.clog 2 n:ℝ) ≤ 11*log K := by
  let m := ⌈10*log K⌉₊
  have hm : 10*log K ≤ (m:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) ≤ (K:ℝ)^2 := by exact_mod_cast (by nlinarith : n ≤ K^2)
  have hK' : 0 < (K:ℝ) := by exact_mod_cast (by omega : 0 < K)
  have he : (K:ℝ)^2 ≤ (2:ℝ)^m := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    nlinarith [log_two_gt_d9]
  have h1 : Nat.clog 2 n ≤ m := Nat.clog_le_of_le_pow (by exact_mod_cast hn'.trans he)
  have h2 : (m:ℝ) < 10*log K+1 := Nat.ceil_lt_add_one (by linarith)
  exact (Nat.cast_le.mpr h1).trans (by linarith)

theorem step_bound (hK : 1000 ≤ K) (hl : 2000000 ≤ log K) :
    (stepExp K:ℝ) ≤ (log K)^3 := by
  have h1 := clog_bound hK (by linarith) (show K+1 ≤ 2*K+1 by omega)
  have h2 := clog_bound hK (by linarith) (show 2*K+1 ≤ 2*K+1 by omega)
  unfold stepExp places copies levels
  push_cast
  have h3 := mul_le_mul h1 h2 (by positivity) (by linarith)
  have h4 : 1 ≤ (log K)^2 := one_le_pow₀ (by linarith)
  linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (log K))]

theorem logNat : Tendsto (fun K : ℕ => log (K:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_root (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, log x ≤ ε*√x := by
  filter_upwards [(isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).def hε,
    eventually_ge_atTop (1:ℝ)] with x h hx
  rw [Real.norm_of_nonneg (log_nonneg hx),
      Real.norm_of_nonneg (rpow_nonneg (by linarith) _),← Real.sqrt_eq_rpow] at h
  exact h

theorem stages_le (hg : 0 < γ) :
    ∀ᶠ K : ℕ in atTop, ∀ s : ℕ, (s:ℝ) ≤ γ*√(log K) →
      (s:ℝ)+1 ≤ (γ+1)*√(log K) ∧ (s:ℝ)+1 ≤ log K := by
  filter_upwards [logNat.eventually (eventually_ge_atTop ((γ+1)^2))] with K h
  intro s hs
  have h1 : γ+1 ≤ √(log K) := Real.le_sqrt_of_sq_le h
  have h2 : (s:ℝ)+1 ≤ (γ+1)*√(log K) := by linarith
  exact ⟨h2,h2.trans ((mul_le_mul_of_nonneg_right h1 (sqrt_nonneg _)).trans_eq
      (mul_self_sqrt (by linarith [sq_nonneg (γ+1)])))⟩

theorem subpower (hg : 0 < γ) (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ s : ℕ, (s:ℝ) ≤ γ*√(log K) →
      ((stepExp K:ℝ)^(s+1)) * log K * (s+1) ≤ (K:ℝ)^ε ∧
        (places K:ℝ) ≤ (K:ℝ)^ε := by
  let δ := ε/(5*(γ+1))
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_ge_atTop (1000:ℕ),logNat.eventually (eventually_ge_atTop 2000000),
    stages_le hg,logNat.eventually (log_root hd)] with K hk hl hs hr
  intro s h
  obtain ⟨hs1,hs2⟩ := hs s h
  have hl1 : 1 ≤ log K := by linarith
  have hK : 0 < (K:ℝ) := by exact_mod_cast (by omega : 0 < K)
  have he : (log K)^(3*(s+1)+2) ≤ (K:ℝ)^ε := by
    have hl' : 0 < log K := by linarith
    rw [Real.rpow_def_of_pos hK,← log_le_iff_le_exp (by positivity),log_pow]
    push_cast
    have h3 : 3*((s:ℝ)+1)+2 ≤ 5*(γ+1)*√(log K) := by linarith [Nat.cast_nonneg (α:=ℝ) s]
    refine (mul_le_mul h3 hr (log_nonneg hl1) (by positivity)).trans_eq ?_
    have he' : 5*(γ+1)*δ = ε := by unfold δ; field_simp
    calc
      _ = (5*(γ+1)*δ)*(√(log K)*√(log K)) := by ring
      _ = _ := by rw [he',mul_self_sqrt hl'.le,mul_comm]
  have hstep := step_bound hk hl
  constructor
  · refine le_trans ?_ he
    rw [pow_add (log K),pow_mul (log K),sq,mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hstep _)
      (mul_le_mul_of_nonneg_left hs2 (by linarith)) (by positivity) (by positivity)
  · have hp : (places K:ℝ) ≤ stepExp K := by
      exact_mod_cast (by unfold stepExp; omega : places K ≤ stepExp K)
    exact ((hp.trans hstep).trans (pow_le_pow_right₀ hl1 (by omega : 3 ≤ 3*(s+1)+2))).trans he
end
end E257.Box
end

/- RowThreshold257 -/
section
namespace E257.Box
open Finset Real Filter
open scoped Classical
noncomputable section
variable {K s D : ℕ} {γ a β : ℝ}

theorem log_bound (_hk : 1000 ≤ K) (s D : ℕ) :
    log (bound K s D) = D*((stepExp K:ℝ)^(s+1)*log K) := by
  rw [bound,Nat.cast_pow,log_pow,rad,Nat.cast_pow,log_pow,Nat.cast_pow]

structure RowBudget (K s D : ℕ) (β : ℝ) : Prop where
  large : 1000 ≤ K
  slots : places K ≤ K
  dim : ∀ k ≤ s, (Branch.mono 1 k).card ≤ D
  lower : 0 < D
  upper : D ≤ K
  stages : (s:ℝ)+1 ≤ log K
  budget : ((s:ℝ)+1)*log (bound K s D) ≤ (K:ℝ)^β

theorem row_budget (hg : 0 < γ) (hb : log 2 / 2 * γ^2 < β) (hb' : β < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ s : ℕ, (s:ℝ) ≤ γ*√(log K) → ∃ D, RowBudget K s D β := by
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  have ha0 : 0 < a := lt_trans (by have := log_pos (by norm_num : (1:ℝ)<2); positivity) ha
  filter_upwards [SmallRadix.reduced_asymptotic ha,subpower hg (sub_pos.mpr ha'),
    stages_le hg,eventually_ge_atTop (1000:ℕ)] with K hd hp hl hk
  intro s hs
  let D := ⌊(K:ℝ)^a⌋₊
  have hK : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hK' : 0 < (K:ℝ) := zero_lt_one.trans_le hK
  have hD : (D:ℝ) ≤ (K:ℝ)^a := Nat.floor_le (by positivity)
  have h1 : ∀ b : ℝ, b ≤ 1 → (K:ℝ)^b ≤ K := by
    intro b he
    exact (rpow_le_rpow_of_exponent_le hK he).trans_eq (rpow_one _)
  obtain ⟨hu,hp'⟩ := hp s hs
  refine ⟨D,hk,Nat.cast_le.mp (hp'.trans (h1 _ (by linarith))),?_,
    Nat.floor_pos.mpr (one_le_rpow hK ha0.le),Nat.cast_le.mp (hD.trans (h1 _ (by linarith))),
    (hl s hs).2,?_⟩
  · intro k hks
    exact Nat.le_floor (hd k ((Nat.cast_le.mpr hks).trans hs))
  · rw [log_bound hk]
    calc
      _ = (D:ℝ)*((stepExp K:ℝ)^(s+1)*log K*(s+1)) := by ring
      _ ≤ (K:ℝ)^a * (K:ℝ)^(β-a) := mul_le_mul hD hu
        (by have := log_nonneg hK; positivity) (by positivity)
      _ = _ := by rw [← rpow_add hK',add_sub_cancel]

theorem RowBudget.pow_bound (h : RowBudget K s D β) :
    (bound K s D:ℝ)^s ≤ exp ((K:ℝ)^β) := by
  have h1 : 1 ≤ (bound K s D:ℝ) := by exact_mod_cast bound_pos h.large s D
  rw [← log_le_iff_le_exp (pow_pos (zero_lt_one.trans_le h1) _),log_pow]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith : (s:ℝ) ≤ s+1)
    (log_nonneg h1)) h.budget

theorem RowBudget.rad_bound (h : RowBudget K s D β) :
    rad K (s+1) ≤ bound K s D ∧ K ≤ bound K s D := by
  have h1 : rad K (s+1) ≤ bound K s D := Nat.le_self_pow h.lower.ne' _
  exact ⟨h1,(rad_ge h.large (s+1)).trans h1⟩
end
end E257.Box
end

/- ExpandBound257 -/
section
namespace E257.Box
open Finset Real Filter
open scoped Classical
noncomputable section
variable {K H s D M R Λ W : ℕ} {γ β β' : ℝ}

theorem sep_power {b c : ℝ} (h : b < c) {M : ℝ} (_hm : 0 < M) :
    ∀ᶠ K : ℕ in atTop, M * (K:ℝ)^b ≤ (K:ℝ)^c := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h) |>.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop M),
      eventually_gt_atTop (0:ℕ)] with K hK hk
  have h1 : M ≤ (K:ℝ)^(c-b) := hK
  rw [rpow_sub (by positivity : 0 < (K:ℝ))] at h1
  exact (le_div_iff₀ (by positivity)).mp h1

theorem expand_le (hm : 1000 ≤ M) (hs : (s:ℝ)+1 ≤ log M) :
    expand s M ≤ M^8 := by
  have h1 : 2^(s+1) ≤ M := by
    have hm' : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
    have h2 : (2:ℝ)^(s+1) ≤ M := by
      rw [← log_le_log_iff (by positivity) hm',log_pow]
      push_cast
      exact (mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9])).trans hs
    exact_mod_cast h2
  have hb : Under M 3 100000000 :=
    le_trans (by norm_num : 100000000 ≤ (1000:ℕ)^3) (Nat.pow_le_pow_left hm _)
  have hm1 := Under.one (le_refl M)
  have hm2 := hm1.add (Under.one (by omega : 1 ≤ M)) (by omega)
  exact ((hb.mul hm1).mul (Under.one h1)).mul
    ((Under.one (by omega : 20 ≤ M)).mul hm2)

theorem RowBudget.expand_bound (h : RowBudget K s D β)
    (hb : 10*(K:ℝ)^β ≤ log H) (hh : 0 < H) :
    let M := bound K s D
    M^10 ≤ H ∧ expand s M ^ s ≤ H := by
  let M := bound K s D
  have hm : 1000 ≤ M := h.large.trans h.rad_bound.2
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hK' : (0:ℝ) < K := by have := h.large; positivity
  have hs := h.stages.trans (log_le_log hK' (Nat.cast_le.mpr h.rad_bound.2))
  have he := expand_le hm hs
  have hmax : M^(10*(s+1)) ≤ H := by
    have hh' : (M:ℝ)^(10*(s+1)) ≤ H := by
      rw [← log_le_log_iff (pow_pos (zero_lt_one.trans_le hm') _) (by positivity),log_pow]
      push_cast
      linarith [h.budget]
    exact_mod_cast hh'
  refine ⟨(Nat.pow_le_pow_right (by omega : 0 < M) (by omega : 10 ≤ 10*(s+1))).trans hmax,?_⟩
  refine (Nat.pow_le_pow_left he s).trans ?_
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by omega : 0 < M) (by omega : 8*s ≤ 10*(s+1))).trans hmax

theorem log_initial (hh : 1000 ≤ H) (hr : R ≤ H) (hm : M ≤ H) (hw : 0 < W)
    (hu : W ≤ (2*M*H+1)^((2*M*H+2)*CRT.depth R H)) : log W ≤ (H:ℝ)^12 := by
  have h : 2 ≤ H := by omega
  have h1 : Under H 1 H := Under.one le_rfl
  have h2 := Under.one h
  have h3 := Under.one (show 1 ≤ H by omega)
  have hl := (h2.mul (Under.one hm)).mul h1
  have hl1 : Under H 4 (2*M*H+1) := hl.add (h3.mono (by omega) (by decide)) h
  have hl2 : Under H 4 (2*M*H+2) := hl.add (h2.mono (by omega) (by decide)) h
  have hd' : Under H 4 (CRT.depth R H) := by
    have h3' : H+H+1 ≤ H^2 := by nlinarith
    have h4 : (R+2) ≤ H^2 - 1 := by
      have : R+2+1 ≤ H^2 := by nlinarith
      omega
    have h5 := Nat.mul_le_mul h4 h3'
    unfold Under CRT.depth
    rw [Nat.sub_mul,one_mul] at h5
    rw [show (4:ℕ) = 2+2 from rfl,pow_add]
    have h6 : 1 ≤ H^2 := Nat.one_le_pow _ _ (by omega)
    have h7 : H^2 ≤ H^2 * H^2 := Nat.le_mul_of_pos_left _ h6
    omega
  have hprod : ((2*M*H+2)*CRT.depth R H)*(2*M*H+1) ≤ H^12 := (hl2.mul hd').mul hl1
  have hlog := log_le_log (by positivity : (0:ℝ) < W) (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow, log_pow] at hlog
  refine hlog.trans ((mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity))
    (by positivity)).trans ?_)
  exact_mod_cast hprod
end
end E257.Box
end

/- Avail257 -/
section
namespace E257.Box
open Finset Real Filter
open scoped Classical
noncomputable section
variable {K H s D M R Λ W : ℕ} {β : ℝ}

def Limit (H : ℕ) := ⌈exp (H:ℝ)⌉₊
structure Avail (H : ℕ) : Prop where
  big : 1000 ≤ H
  high : H^2 ≤ Limit H
  lo : (H:ℝ) ≤ log (Limit H)
  hi : log (Limit H) ≤ 2*H
  use : ∀ T : ℝ, (H:ℝ) ≤ T → 1 < T ∧ ∀ n : ℕ, 0 < n → n^10 ≤ H →
    Sieve.Room T n (Sieve.depth T)

theorem available : ∀ᶠ H : ℕ in atTop, Avail H := by
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).def
    (by norm_num : (0:ℝ)<1/2)
  obtain ⟨T₀,hT⟩ := eventually_atTop.1 (Sieve.regular (zero_lt_one : (0:ℝ)<1))
  filter_upwards [eventually_ge_atTop (1000:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop T₀)] with H hh hl he
  have h0 : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have h0' := zero_lt_one.trans_le h0
  have h2 : exp H ≤ (Limit H:ℝ) := Nat.le_ceil _
  have h3 := (exp_pos _).trans_le h2
  rw [rpow_one,Real.norm_of_nonneg (log_nonneg h0),Real.norm_of_nonneg h0'.le] at hl
  refine ⟨hh,?_,(le_log_iff_exp_le h3).mpr h2,?_,?_⟩
  · have h4 : (H:ℝ)^2 ≤ exp H := by
      rw [← log_le_iff_le_exp (by positivity),log_pow]; push_cast; linarith
    exact_mod_cast h4.trans h2
  · have hl' : (Limit H:ℝ) < exp H+1 := Nat.ceil_lt_add_one (exp_pos _).le
    rw [log_le_iff_le_exp h3,two_mul,exp_add]
    nlinarith [add_one_le_exp (H:ℝ)]
  · intro T ht
    have h4 := hT T (le_trans he ht)
    refine ⟨h4.1,fun n hn hn' => (h4.2 n hn ?_).1⟩
    have hn1 : (n:ℝ)^10 ≤ T := (by exact_mod_cast hn' : (n:ℝ)^10 ≤ H).trans ht
    have hn2 := rpow_le_rpow (by positivity) hn1 (by norm_num : (0:ℝ)≤1/10)
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (n:ℝ))] at hn2
    norm_num at hn2
    exact hn2

theorem Avail.admiss (h : Avail H) (hm : M^10 ≤ H) (s : ℕ) (A : ℕ) (ha : Limit H ≤ A)
    (n : ℕ) (hn : 0 < n) (hn' : n ≤ M) :
    1 < log (heightAt A s n) ∧ Sieve.Room (log (heightAt A s n)) n
      (Sieve.depth (log (heightAt A s n))) := by
  have hl : 2 ≤ Limit H := by
    have h1 := (Nat.pow_le_pow_left h.big 2).trans h.high
    omega
  have h1 := (height_lb (hl.trans ha) hn s).2
  have h2 := h.lo.trans (log_le_log (by exact_mod_cast (by omega : 0 < Limit H))
    (Nat.cast_le.mpr (ha.trans ((by omega : A ≤ 4*A).trans h1))))
  have h3 := h.use _ h2
  exact ⟨h3.1,h3.2 n hn ((Nat.pow_le_pow_left hn' 10).trans hm)⟩

theorem Avail.cap_bound (h : Avail H) (hw : 0 < W) (hl : log W ≤ (H:ℝ)^12)
    (he : expand s M ^ s ≤ H) :
    log (cap (Limit H) W s M s) ≤ (H:ℝ)^14 := by
  have hH : (2:ℝ) ≤ H := by exact_mod_cast (show 2 ≤ H by have := h.big; omega)
  have h1 : (0:ℝ) < Limit H := (exp_pos _).trans_le (Nat.le_ceil _)
  have h2 : 2*(H:ℝ) ≤ (H:ℝ)^12 := by
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ (H:ℝ)) (by decide : 2 ≤ 12))
    nlinarith
  rw [cap,Nat.cast_pow,log_pow,Nat.cast_mul,log_mul h1.ne' (by positivity)]
  calc
    _ ≤ (H:ℝ)*(2*H^12) := by
      have h3 : log (Limit H) + log W ≤ 2*(H:ℝ)^12 := by linarith [h.hi]
      exact (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (by positivity))
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hH (show (0:ℝ) ≤ (H:ℝ)^13 by positivity)]
end
end E257.Box
end

/- Tables257 -/
section
namespace E257.Box
open Finset Real Filter CRT
open scoped Classical
noncomputable section
variable {K H s D R a W r : ℕ} {γ β β' : ℝ}

structure Tables (K H s R a : ℕ) (β : ℝ) where
  W₀ : ℕ
  r₀ : ℕ
  t : Tower K H s W₀ r₀
  init : First a R (K+1) H W₀ r₀
  big : 1000 ≤ K
  room : K+1 ≤ H
  length : (s:ℝ)+1 ≤ log K
  level : 10*(K:ℝ)^β ≤ log H
  positive : H < W₀
  small : ∀ p : ℕ, p.Prime → p ≤ 2*H*H → p ∣ W₀
  rows : (Fintype.card t.Idx:ℝ) ≤ exp ((K:ℝ)^β)
  modsize : (t.W:ℝ) ≤ exp ((H:ℝ)^14)
  shifts : ∀ i j, 1 ≤ j → j ≤ H → ((t.h i j).natAbs:ℝ) ≤ exp (3*(H:ℝ)^14)

theorem Tables.card_le (u : Tables K H s R a β) : Fintype.card u.t.Idx ≤ H := by
  have hp : (0:ℝ) < H := by exact_mod_cast (by have := u.room; omega : 0 < H)
  have hle : (K:ℝ)^β ≤ log H := by linarith [u.level, show 0 ≤ (K:ℝ)^β by positivity]
  exact Nat.cast_le.mp (u.rows.trans ((exp_le_exp.mpr hle).trans_eq (exp_log hp)))

theorem build_tables (h : RowBudget K s D β) (hv : Avail H) (hr : R ≤ H)
    (ha : 0 < a) (ha' : a ≤ R) (hle : 10*(K:ℝ)^β ≤ log H) :
    Nonempty (Tables K H s R a β) := by
  have hK := h.large
  have hH := hv.big
  let M := bound K s D
  obtain ⟨hm,he⟩ := h.expand_bound hle (by omega)
  have hk : K ≤ M := h.rad_bound.2
  have hn : M < H := by
    have h1 : M^2 ≤ M^10 := Nat.pow_le_pow_right (by omega) (by decide)
    exact lt_of_lt_of_le (by nlinarith : M < M^2) (h1.trans hm)
  have hkh : K+1 ≤ H := by omega
  obtain ⟨W,r,hw,hup,hsmall,hres⟩ := small_primes ha ha' hkh (by
    nlinarith : a ≤ 2*H*H)
  have hw0 := Nat.zero_lt_of_lt hw
  have hp : Inputs K H s (Limit H) W D := by
    refine ⟨hK,hkh,?_,h.slots,?_,h.dim,h.upper,hw0,?_,hv.admiss hm s⟩
    · exact le_trans (by nlinarith : 8*(K+H+1) ≤ H^2) hv.high
    · exact (Nat.mul_le_mul_left H (h.rad_bound.1.trans hn.le)).trans ((sq H).symm.le.trans hv.high)
    · intro p hpr h1
      exact hsmall p hpr (h1.trans (by change 2*M ≤ 2*H*H; nlinarith))
  obtain ⟨t,ht,hN,hb⟩ := hp.plan.terminal (hres r (Nat.ModEq.refl _)) hw0
  have hlog := log_initial hH hr (le_refl H) hw0 hup
  have hcap := hv.cap_bound hw0 hlog he
  let L := cap (Limit H) W s M s
  have ht' : t.W ≤ L := ht
  have hL : 0 < L := t.modpos.trans_le ht'
  have hub : (L:ℝ) ≤ exp ((H:ℝ)^14) := (log_le_iff_le_exp (by positivity)).mp hcap
  refine ⟨W,r,t,hres r (Nat.ModEq.refl _),hK,hkh,h.stages,hle,hw,hsmall,?_,
    (Nat.cast_le.mpr ht').trans hub,?_⟩
  · have h1 : Fintype.card t.Idx ≤ M^s := hN
    exact le_trans (by exact_mod_cast h1 : (Fintype.card t.Idx:ℝ) ≤ (bound K s D:ℝ)^s) h.pow_bound
  · intro i j hj hj'
    have h1 : (t.h i j).natAbs ≤ L^3 := hb i j hj hj'
    refine (Nat.cast_le.mpr h1).trans ?_
    rw [Nat.cast_pow,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hub _

/-- The growing-row construction, for the two-symbol threshold. -/
theorem tables (hg : 0 < γ) (hb : log 2 / 2 * γ^2 < β) (hβ : β < β') (hβ' : β' < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ s : ℕ, (s:ℝ) ≤ γ*√(log K) →
      ∀ H : ℕ, exp ((K:ℝ)^β') ≤ H → ∀ R ≤ H, ∀ a ∈ Icc 1 R,
        Nonempty (Tables K H s R a β) := by
  obtain ⟨h₀,hv⟩ := eventually_atTop.1 available
  have hp : 0 < β' :=
    (lt_trans (by have := log_pos (by norm_num : (1:ℝ)<2); positivity) hb).trans hβ
  have ht : Tendsto (fun K : ℕ => exp ((K:ℝ)^β')) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)
  filter_upwards [row_budget hg hb (hβ.trans hβ'),sep_power hβ (show (0:ℝ)<10 by norm_num),
    ht.eventually (eventually_ge_atTop (h₀:ℝ))] with K h hs hh
  intro s hsk H hH R hr a ha
  obtain ⟨_,hd⟩ := h s hsk
  have hv' := hv H (Nat.cast_le.mp (le_trans hh hH))
  obtain ⟨ha,ha'⟩ := mem_Icc.mp ha
  exact build_tables hd hv' hr ha ha' (hs.trans ((le_log_iff_exp_le
    ((exp_pos _).trans_le hH)).mpr hH))
end
end E257.Box
end

/- PoolScale257 -/
section
namespace E257.Pool
open Finset Real Filter Sieve
noncomputable section
variable {R W j a x : ℕ} {t η : ℝ}

def modulus (R : ℕ) := (Nat.factorial (2*R+2))^2
def rate (R : ℕ) := 1 / (200000 * (R:ℝ)^4)
def num (t : ℝ) (W : ℕ) := ⌊exp t / W⌋₊
def start (t : ℝ) (W : ℕ) := W * (num t W + 1)

theorem mod_pos (R : ℕ) : 0 < modulus R := pow_pos (Nat.factorial_pos _) _

theorem mod_small (p : ℕ) (hp : p.Prime) (h : p ≤ 2*1*R) : p ∣ modulus R :=
  (Nat.dvd_factorial hp.pos (by omega : p ≤ 2*R+2)).trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))

theorem exact_factors (ha : modulus R ∣ a) (hj : 0 < j) (hj' : j ≤ R) (x : ℕ) :
    Nat.gcd (a+j) (modulus R) = j ∧
    Nat.Coprime (quotient (a+j) (modulus R) x) (modulus R) := by
  let F := Nat.factorial (2*R+2)
  have hd : j ∣ F := Nat.dvd_factorial hj (by omega)
  have hd' : j ∣ modulus R := hd.trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))
  have hg : Nat.gcd (a+j) (modulus R) = j := by
    obtain ⟨c,rfl⟩ := ha
    rw [add_comm,Nat.gcd_add_mul_left_left,Nat.gcd_eq_left hd']
  refine ⟨hg,?_⟩
  have h : modulus R ∣ a + modulus R * x := dvd_add ha (dvd_mul_right _ _)
  obtain ⟨d,hd⟩ := hd
  obtain ⟨c,hc⟩ := h
  have he : val (a+j) (modulus R) x = j*(1+d*c*F) := by
    unfold Sieve.val
    rw [add_right_comm,hc]
    change F^2*c+j = _
    rw [hd]
    ring
  rw [quotient,hg,he,Nat.mul_div_cancel_left _ hj]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_add_mul_right_left]
  exact Nat.coprime_one_left _

theorem rate_ok (hR : 0 < R) : 0 < rate R ∧ rate R ≤ 1 := by
  unfold rate
  have h : (1:ℝ) ≤ R := by exact_mod_cast hR
  refine ⟨by positivity,div_le_one_of_le₀ ?_ (by positivity)⟩
  linarith [show (1:ℝ) ≤ (R:ℝ)^4 from one_le_pow₀ h]

theorem rate_cut (hr : R ≤ depth t) :
    Z t 1 (depth t) R = exp (rate R*t) := by
  rw [Z,cut,divisor_low hr,rate,Nat.cast_one,mul_one]
  congr 1
  ring

theorem progression (hw : 0 < W) (t : ℝ) (hx : x < num t W) :
    exp t < (val (start t W) W x:ℝ) ∧ (val (start t W) W x:ℝ) ≤ 2*exp t := by
  have h1 : (0:ℝ) < W := by exact_mod_cast hw
  have h2 : exp t < ((num t W:ℝ)+1)*W := (div_lt_iff₀ h1).mp (Nat.lt_floor_add_one _)
  have h3 : (num t W:ℝ)*W ≤ exp t :=
    (le_div_iff₀ h1).mp (Nat.floor_le (by positivity))
  have h4 : (x:ℝ)+1 ≤ num t W := by exact_mod_cast hx
  unfold Sieve.val start
  push_cast
  constructor
  · linarith [mul_nonneg h1.le (Nat.cast_nonneg (α:=ℝ) x)]
  · linarith [mul_le_mul_of_nonneg_left h4 h1.le]

theorem many (hw : 0 < W) :
    ∀ᶠ t : ℝ in atTop, exp (98*t/100) ≤ num t W := by
  have h : Tendsto (fun t : ℝ => exp ((1/50)*t)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<1/50))
  filter_upwards [h.eventually (eventually_ge_atTop (2*W:ℝ)),eventually_ge_atTop (0:ℝ)]
    with t ht ht'
  have he : 1 ≤ exp (98*t/100) := one_le_exp (by positivity)
  have h' := mul_le_mul_of_nonneg_right ht (exp_pos (98*t/100)).le
  rw [← exp_add,show 1/50*t+98*t/100 = t by ring] at h'
  have h1 : (0:ℝ) < W := by exact_mod_cast hw
  have h2 : exp t < ((num t W:ℝ)+1)*W := (div_lt_iff₀ h1).mp (Nat.lt_floor_add_one _)
  apply le_of_mul_le_mul_right _ h1
  linarith [mul_le_mul_of_nonneg_right he h1.le]

theorem room (R : ℕ) :
    ∀ᶠ t : ℝ in atTop, 1 < t ∧ Room t 1 (depth t) ∧ R ≤ depth t ∧ (R:ℝ) ≤ exp t := by
  filter_upwards [regular (show (0:ℝ)<1 by norm_num),
    tendsto_log_atTop.eventually (eventually_ge_atTop (R:ℝ)),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (R:ℝ))] with t ht hl he
  have h1 : ((1:ℕ):ℝ) ≤ t^((1:ℝ)/10) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow ht.1.le (by norm_num)
  exact ⟨ht.1,(ht.2 1 (by decide) h1).1,Nat.cast_le.mp
    (le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) R]) (Nat.le_ceil (100*log t))),he⟩
end
end E257.Pool
end

/- PoolCost257 -/
section
namespace E257.Pool
open Finset Real Filter Sieve
noncomputable section

theorem exp_decay {a : ℝ} (ha : a < 0) :
    Tendsto (fun t : ℝ => exp (a*t)) atTop (nhds 0) :=
  tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)

theorem small_cost {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) (R : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ B : Finset ℕ, (B.card:ℝ) ≤ 2 * exp (η*t/3) →
      R * badCost B (exp (η*t)) (√(3 * exp t)) (exp (-3*t/4)) ≤ 1/2 := by
  have h₁ := (exp_decay (show -η < 0 by linarith)).const_mul 16
  have h₂ := (exp_decay (by norm_num : (-1/4:ℝ)<0)).const_mul (√3)
  have h₃ := (exp_decay (show η/3-η < 0 by linarith)).const_mul 16
  have h₄ := (exp_decay (show η/3-3/4 < 0 by linarith)).const_mul 2
  let f (t : ℝ) := (R:ℝ) * (16 * exp (-η*t) + √3 * exp (-1/4*t) +
    (16 * exp ((η/3-η)*t) + 2 * exp ((η/3-3/4)*t)))
  have h : Tendsto f atTop (nhds 0) := by
    simpa only [mul_zero,add_zero] using ((h₁.add h₂).add (h₃.add h₄)).const_mul (R:ℝ)
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with t ht
  intro B hb
  refine le_trans ?_ (le_of_lt ht)
  unfold f badCost
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hs : √(exp t) = exp (t/2) := by
    rw [← Real.sqrt_sq (exp_pos (t/2)).le,sq,← exp_add,add_halves]
  rw [sqrt_mul (by norm_num),hs]
  apply add_le_add
  · rw [mul_assoc,← exp_add,show t/2+-3*t/4 = -1/4*t by ring,neg_mul, exp_neg,div_eq_mul_inv]
  · refine le_trans (mul_le_mul_of_nonneg_right hb (by positivity)) ?_
    rw [mul_add,div_eq_mul_inv 8,← exp_neg]
    rw [show (η/3-η)*t = η*t/3+ -(η*t) by ring,
      show (η/3-3/4)*t = η*t/3 + -3*t/4 by ring, exp_add,exp_add]
    exact le_of_eq (by ring)
end
end E257.Pool
end

/- MeanTail257 -/
section
namespace E257.Sieve
open Finset Real Filter
open scoped Classical
noncomputable section
variable (A : Set ℕ) {S : Finset ℕ} {b R : ℕ}

theorem mean_tail (hb : 2 ≤ b) (m : ℕ → ℕ) (f : ℕ → ℝ)
    (hf : Summable fun j => f j * (1/(b:ℝ))^j)
    (hm : ∀ j > R, ∑ x ∈ S, (F A (m x + j):ℝ) ≤ f j * S.card) :
    (∑ x ∈ S, T A b (m x + R)) * (1/(b:ℝ))^R ≤
    (∑' k : ℕ, f (k+(R+1)) * (1/(b:ℝ))^(k+(R+1))) * S.card := by
  have h₁ := (hasSum_sum (f:=fun x k => (F A (m x+R+k+1):ℝ) * (1/(b:ℝ))^(k+1))
    (a:=fun x => T A b (m x+R)) (s:=S) (fun x _ => tail_series A hb _)).mul_right ((1/(b:ℝ))^R)
  have h₂ := (((summable_nat_add_iff (R+1)).mpr hf).hasSum).mul_right (S.card:ℝ)
  rw [← h₁.tsum_eq,← h₂.tsum_eq]
  refine h₁.summable.tsum_le_tsum (fun k => ?_) h₂.summable
  simp only [← sum_mul, mul_assoc, ← pow_add]
  have h' (x : ℕ) : m x + R + k + 1 = m x + (k+(R+1)) := by omega
  simp_rw [h',show k+1+R = k+(R+1) by omega]
  convert mul_le_mul_of_nonneg_right (hm (k+(R+1)) (by omega))
    (show 0 ≤ (1/(b:ℝ))^(k+(R+1)) by positivity) using 1
  ring

theorem major_summable (hb : 2 ≤ b) :
    Summable fun j => major j * (1/(b:ℝ))^j := by
  have h1 : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hh : ‖exp (1/4) * (1/(b:ℝ))‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc,mul_one,
      div_lt_iff₀ (by positivity),one_mul]
    exact (exp_lt_exp.mpr (by norm_num : (1:ℝ)/4 < 1/2)).trans_le (exp_half_le_two.trans h1)
  refine ((summable_pow_mul_geometric_of_norm_lt_one 13 hh).mul_left 40000000000000).congr ?_
  intro j
  rw [mul_pow,← exp_nat_mul,major]
  rw [show (j:ℝ)*(1/4) = j/4 by ring]
  ring

def tailPrice (b R : ℕ) := ∑' k : ℕ, major (k+(R+1)) * (1/(b:ℝ))^(k+(R+1))

theorem fix_R (b : ℕ) (D : ℤ) :
    ∃ R : ℕ, 1 ≤ R ∧ (D:ℝ) * tailPrice b R < 1/2 := by
  have h := (tendsto_sum_nat_add (fun j => major j * (1/(b:ℝ))^j)).comp
    (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun R => (D:ℝ) * tailPrice b R) atTop (nhds 0) := by
    simpa only [mul_zero] using! h.const_mul (D:ℝ)
  exact ((eventually_ge_atTop (1:ℕ)).and (ht.eventually
    (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)))).exists

theorem select_offset (hb : 2 ≤ b) {D : ℤ} (hD : 0 < D)
    {u : ℕ → ℤ} (hu : ∀ m, (u m:ℝ) = D * T A b m)
    (hR : (D:ℝ)*tailPrice b R < 1/2)
    (m : ℕ → ℕ) (hm : ∀ j > R, ∑ x ∈ S, (F A (m x + j):ℝ) ≤ major j * S.card)
    (hs : S.Nonempty) {G : Finset ℕ} (hg : G ⊆ S) (hg' : (S.card:ℝ)/2 ≤ G.card) :
    ∃ x ∈ G, u (m x+R) < (b:ℤ)^R := by
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hpos : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have h := mean_tail A hb m major (major_summable hb) hm
  change _ ≤ tailPrice b R * (S.card:ℝ) at h
  by_contra! hn
  have hsum : (G.card:ℝ) * (b:ℝ)^R ≤ (D:ℝ) * ∑ x ∈ S, T A b (m x+R) := by
    rw [mul_sum]
    refine le_trans (b:=∑ x ∈ G, (D:ℝ) * T A b (m x+R)) ?_
      (sum_le_sum_of_subset_of_nonneg hg fun x _ _ => mul_nonneg (by positivity) (T_pos A hb _))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    rw [← hu]
    exact_mod_cast hn x hx
  have h' := mul_le_mul_of_nonneg_right hsum (show 0 ≤ (1/(b:ℝ))^R by positivity)
  rw [mul_assoc,← mul_pow,mul_one_div_cancel hb'.ne',one_pow,mul_one,mul_assoc] at h'
  have h'' := h'.trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [← mul_assoc] at h''
  linarith [mul_lt_mul_of_pos_right hR hpos]
end
end E257.Sieve
end

/- PoolPiece257 -/
section
namespace E257.Pool
open Finset Real Filter Sieve
open scoped Classical
noncomputable section
variable {A : Set ℕ} {B : Finset ℕ} {b R j m a W x : ℕ} {t η : ℝ}

/-- e is the product of the large prime set. -/
structure Piece (A : Set ℕ) (B : Finset ℕ) (R t₀ : ℕ) (η t : ℝ) (c e : ℕ) : Prop where
  start : 1 ≤ c
  stop : c ≤ R
  selected : c*e ∈ A
  large : 1 < e
  squarefree : Squarefree e
  size : e.primeFactors.card ≤ t₀
  rough : Sieve.rough (exp (η*t)) e
  clean : ∀ p : ℕ, p.Prime → p ∣ e → p ∉ B
  bound : (e:ℝ) ≤ 3*exp t

theorem get_piece {q d : ℕ} (ht : log 3 ≤ t) (ht' : 0 < t) (hη : 0 < η)
    (hj : 0 < j) (hj' : j ≤ R) (hd : d ∈ A) (hjd : ¬ d ∣ j)
    (hdq : d ∣ j*q) (hq : 0 < q) (hbig : (q:ℝ) ≤ 3*exp t)
    (hr : rough (exp (η*t)) q) (hc : clean B q) :
    ∃ c e, Piece A B R ⌈2/η⌉₊ η t c e := by
  obtain ⟨c,e,hc',he,rfl⟩ := Nat.dvd_mul.mp hdq
  have he' : 0 < e := Nat.pos_of_dvd_of_pos he hq
  have he1 : 1 < e := by
    by_contra! h
    have : e = 1 := by omega
    exact hjd (by simpa [this] using hc')
  have hub := (Nat.cast_le.mpr (Nat.le_of_dvd hq he)).trans hbig
  have her : rough (exp (η*t)) e := fun p hp hd => hr p hp (hd.trans he)
  refine ⟨c,e,Nat.pos_of_dvd_of_pos hc' hj,(Nat.le_of_dvd hj hc').trans hj',hd,he1,
    hc.1.squarefree_of_dvd he,?_,her,fun p hp hd => hc.2 p hp (hd.trans he),hub⟩
  have hlog := (rough_length he'.ne' her).trans (log_le_log (by positivity) hub)
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hlog
  have hlen : (e.primeFactorsList.length:ℝ) ≤ 2/η := by
    apply (le_div_iff₀ hη).mpr
    apply le_of_mul_le_mul_right _ ht'
    linarith
  have hle : e.primeFactors.card ≤ e.primeFactorsList.length := List.toFinset_card_le _
  exact hle.trans (Nat.cast_le.mp (hlen.trans (Nat.le_ceil _)))

theorem one_piece (hb : 2 ≤ b) (hi : A.Infinite)
    {D : ℤ} (hD : 0 < D) {u : ℕ → ℤ} (hu : ∀ m, (u m:ℝ) = D * T A b m)
    (hs : ∀ m, u (m+1) = b*u m - D*F A (m+1)) (hR : 0 < R)
    (hprice : (D:ℝ) * tailPrice b R < 1/2) :
    ∀ᶠ t : ℝ in atTop, ∀ B : Finset ℕ, (B.card:ℝ) ≤ 2 * exp (rate R*t/3) →
      ∃ c e, Piece A B R ⌈2/rate R⌉₊ (rate R) t c e := by
  obtain ⟨hη,hη'⟩ := rate_ok hR
  let W := modulus R
  have hw := mod_pos R
  filter_upwards [room R,many hw,small_cost hη hη' R,eventually_ge_atTop (log 3)]
    with t ht hmany hcost hlog
  intro B hB
  obtain ⟨ht,hroom,hdepth,hlarge⟩ := ht
  let a := start t W
  have ha : W ∣ a := dvd_mul_right _ _
  let f : Fin 1 → ℕ → ℕ := fun _ j => a+j
  let S := sifted t 1 (num t W) W f
  have hc : Column S t 1 (num t W) W f :=
    make_column ht (by decide) hw hroom hmany f
  have hm (x) (hx : x ∈ S) := progression hw t (mem_range.mp (hc.sub hx))
  have hbnd (j : ℕ) (hj : j ∈ Icc 1 R) : Bounded S t (a+j) W := by
    intro x hx
    obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
    have h1 : val (a+j) W x = val a W x + j := by unfold Sieve.val; omega
    rw [h1,Nat.cast_add]
    have h2 : (val a W x:ℝ) ≤ 2*exp t := (hm x hx).2
    exact ⟨by omega,by linarith [show (j:ℝ) ≤ R from Nat.cast_le.mpr hj']⟩
  have hr (j : ℕ) (hj : j ∈ Icc 1 R) (x) (hx : x ∈ S) :
      rough (exp (rate R*t)) (quotient (a+j) W x) := by
    obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
    rw [← rate_cut hdepth]
    exact hc.rough_at ht (by decide) hw hdepth mod_small 0 hj hj' hx (exact_factors ha hj hj' x).2
  have hkeep := keep_half (B:=B) hc.classes (exp_pos _).le hw (one_le_exp (show 0 ≤ rate R*t by
    have : 0 < t := zero_lt_one.trans ht
    positivity)) (Icc 1 R) (fun j => a+j) hbnd hr (by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hcost B hB)
  obtain ⟨x,hx,hsmall⟩ := select_offset A hb hD hu hprice (val a W)
    (fun j hj => hc.mean_progression A ht ha (fun x hx => (hm x hx).2) j (by omega))
    hc.classes.nonempty (filter_subset _ _) hkeep
  obtain ⟨hx,hclean⟩ := mem_filter.mp hx
  have hmpos : 0 < val a W x := Nat.cast_pos.mp ((exp_pos _).trans (hm x hx).1)
  obtain ⟨j,hj,hj',d,hd,hdiv,hnd⟩ := surplus A hb hi hD hu hs hmpos hsmall
  have he : val a W x+j = j*quotient (a+j) W x := by
    rw [show val a W x+j = val (a+j) W x by unfold Sieve.val; omega]
    conv_lhs => rw [val_factor,(exact_factors ha hj hj' x).1]
  rw [he] at hdiv
  have hj0 := mem_Icc.mpr ⟨hj,hj'⟩
  have hq := (hbnd j hj0).quots x hx
  rw [sq_sqrt (by positivity)] at hq
  exact get_piece hlog (zero_lt_one.trans ht) hη hj hj' hd hnd hdiv hq.1 hq.2
    (hr j hj0 x hx) (hclean j hj0)
end
end E257.Pool
end

/- PoolGreedy257 -/
section
namespace E257.Pool
open Finset Real Filter
open scoped Classical
noncomputable section
variable {A : Set ℕ} {B : Finset ℕ} {b R t₀ n : ℕ} {t η : ℝ}

def Separated (E : Finset ℕ) :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Nat.Coprime e f

theorem greedy (h : ∀ C : Finset ℕ, (C.card:ℝ) ≤ 2*exp (η*t/3) →
    ∃ c e, Piece A C R t₀ η t c e) (hb : (B.card:ℝ) ≤ exp (η*t/3))
    (hn : (n:ℝ)*t₀ ≤ exp (η*t/3)) :
    ∃ E : Finset ℕ, E.card = n ∧ (∀ e ∈ E, ∃ c, Piece A B R t₀ η t c e) ∧ Separated E := by
  induction n with
  | zero => exact ⟨∅,by simp [Separated]⟩
  | succ n ih =>
    push_cast at hn
    obtain ⟨E,hE,hpiece,hsep⟩ := ih (by linarith [Nat.cast_nonneg (α:=ℝ) t₀])
    let C := B ∪ E.biUnion Nat.primeFactors
    have hsz : (C.card:ℝ) ≤ 2*exp (η*t/3) := by
      have h1 : C.card ≤ B.card + n*t₀ := by
        refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
        refine card_biUnion_le.trans (le_trans
          (sum_le_sum (g:=fun _ => t₀) (fun e he => ?_)) ?_)
        · obtain ⟨c,hc⟩ := hpiece e he
          exact hc.size
        · simp [hE]
      have h2 := Nat.cast_le (α:=ℝ) |>.mpr h1
      push_cast at h2
      linarith [Nat.cast_nonneg (α:=ℝ) t₀]
    obtain ⟨c,e,he⟩ := h C hsz
    have hcop (f) (hf : f ∈ E) : Nat.Coprime e f := by
      apply Nat.coprime_of_dvd
      intro p hp hpe hpf
      obtain ⟨d,hd⟩ := hpiece f hf
      exact he.clean p hp hpe (mem_union_right _ (mem_biUnion.mpr ⟨f,hf,
        Nat.mem_primeFactors.mpr ⟨hp,hpf,by have := hd.large; omega⟩⟩))
    have hne : e ∉ E := fun he' => he.large.ne' ((Nat.coprime_self e).mp (hcop e he'))
    refine ⟨insert e E,by rw [card_insert_of_notMem hne,hE],?_,?_⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl|hf
      · exact ⟨c,{he with clean := fun p hp hpe hpb => he.clean p hp hpe (mem_union_left _ hpb)}⟩
      · exact hpiece f hf
    · intro f hf g hg hfg
      rcases mem_insert.mp hf with rfl|hfE <;> rcases mem_insert.mp hg with rfl|hg
      · contradiction
      · exact hcop g hg
      · exact (hcop f hfE).symm
      · exact hsep f hfE g hg hfg

theorem common (hR : 0 < R) (h : ∀ C : Finset ℕ, (C.card:ℝ) ≤ 2*exp (η*t/3) →
    ∃ c e, Piece A C R t₀ η t c e) (hb : (B.card:ℝ) ≤ exp (η*t/3))
    (hn : ((R*n:ℕ):ℝ)*t₀ ≤ exp (η*t/3)) :
    ∃ c ∈ Icc 1 R, ∃ E : Finset ℕ, n ≤ E.card ∧
      (∀ e ∈ E, Piece A B R t₀ η t c e) ∧ Separated E := by
  obtain ⟨E,hE,hpiece,hsep⟩ := greedy h hb hn
  choose! f hf using hpiece
  have hmap (e) (he : e ∈ E) : f e ∈ Icc 1 R :=
    mem_Icc.mpr ⟨(hf e he).start,(hf e he).stop⟩
  obtain ⟨c,hc,hcard⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hmap
    (nonempty_Icc.mpr hR) (n:=n) (by rw [hE,Nat.card_Icc,Nat.add_sub_cancel])
  refine ⟨c,hc,E.filter (fun e => f e = c),hcard,?_,?_⟩
  · intro e he
    obtain ⟨heE,rfl⟩ := mem_filter.mp he
    exact hf e heE
  · exact fun e he g hg => hsep e (mem_filter.mp he).1 g (mem_filter.mp hg).1

theorem ample (hη : 0 < η) (R t₀ : ℕ) :
    ∀ᶠ t : ℝ in atTop, ((R*⌈exp (η*t/4)⌉₊:ℕ):ℝ)*t₀ ≤ exp (η*t/3) := by
  have h : Tendsto (fun t : ℝ => exp ((η/12)*t)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity : (0:ℝ)<η/12))
  filter_upwards [h.eventually (eventually_ge_atTop (2*R*t₀:ℝ)),eventually_ge_atTop (0:ℝ)]
    with t ht ht'
  have h1 := one_le_exp (show 0 ≤ η*t/4 by positivity)
  have h2 : (⌈exp (η*t/4)⌉₊:ℝ) ≤ 2*exp (η*t/4) :=
    (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by linarith)
  push_cast
  calc
    _ ≤ (R:ℝ)*(2*exp (η*t/4))*t₀ := by gcongr
    _ = 2*R*t₀*exp (η*t/4) := by ring
    _ ≤ exp (η/12*t)*exp (η*t/4) := by gcongr
    _ = _ := by rw [← exp_add]; congr 1; ring
end
end E257.Pool
end

/- SupplyLemma257 -/
section
namespace E257.Pool
open Finset Real Filter
open scoped Classical
noncomputable section
variable {A : Set ℕ} {b R t₀ : ℕ} {η : ℝ}

/-- Prime sets are stored by their squarefree products e. -/
def Abundant (A : Set ℕ) (R t₀ : ℕ) (η : ℝ) :=
  ∀ᶠ M : ℝ in atTop, ∀ B : Finset ℕ, (B.card:ℝ) ≤ M^(η/3) →
    ∃ c ∈ Icc 1 R, ∃ E : Finset ℕ, M^(η/4) ≤ E.card ∧
      (∀ e ∈ E, Piece A B R t₀ η (log M) c e) ∧ Separated E

theorem abundant (hb : 2 ≤ b) (hi : A.Infinite) (hq : ¬ Irrational (S A b)) :
    ∃ R t₀ : ℕ, ∃ η : ℝ, 0 < R ∧ 0 < t₀ ∧ 0 < η ∧ Abundant A R t₀ η := by
  obtain ⟨D,hD,u,hu,hs⟩ := integer_tails A hb hq
  obtain ⟨R,hR,hr⟩ := Sieve.fix_R b D
  have hη := (rate_ok hR).1
  let t₀ := ⌈2/rate R⌉₊
  refine ⟨R,t₀,rate R,hR,Nat.ceil_pos.mpr (by positivity),hη,?_⟩
  unfold Abundant
  filter_upwards [tendsto_log_atTop.eventually (one_piece hb hi hD hu hs hR hr),
    tendsto_log_atTop.eventually (ample hη R t₀),eventually_gt_atTop (0:ℝ)] with M h1 h2 hM
  intro B hB
  rw [Real.rpow_def_of_pos hM,show log M * (rate R/3) = rate R*log M/3 by ring] at hB
  obtain ⟨c,hc,E,hE,hpiece,hsep⟩ := common hR h1 hB h2
  refine ⟨c,hc,E,?_,hpiece,hsep⟩
  rw [Real.rpow_def_of_pos hM,show log M * (rate R/4) = rate R*log M/4 by ring]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hE)

/-- Lemma 4 stated directly with finite sets of primes. -/
theorem disjoint_witnesses (hb : 2 ≤ b) (hi : A.Infinite) (hq : ¬ Irrational (S A b)) :
    ∃ R t₀ : ℕ, ∃ η : ℝ, 0 < R ∧ 0 < t₀ ∧ 0 < η ∧
      ∀ᶠ M : ℝ in atTop, ∀ B : Finset ℕ, (B.card:ℝ) ≤ M^(η/3) →
        ∃ c ∈ Icc 1 R, ∃ V : Finset (Finset ℕ), M^(η/4) ≤ V.card ∧
          (∀ v ∈ V, v.Nonempty ∧ v.card ≤ t₀ ∧ (c * ∏ p ∈ v, p) ∈ A ∧
            ∀ p ∈ v, Nat.Prime p ∧ p ∉ B ∧ M^η < p ∧ (p:ℝ) ≤ 3*M) ∧
          ∀ v ∈ V, ∀ w ∈ V, v ≠ w → Disjoint v w := by
  obtain ⟨R,t₀,η,hr,ht,hη,hA⟩ := abundant hb hi hq
  refine ⟨R,t₀,η,hr,ht,hη,?_⟩
  unfold Abundant at hA
  filter_upwards [hA,eventually_gt_atTop (0:ℝ)] with M hm hM
  intro B hB
  obtain ⟨c,hc,E,hE,hpiece,hsep⟩ := hm B hB
  have prod (e) (he : e ∈ E) := Nat.prod_primeFactors_of_squarefree (hpiece e he).squarefree
  have hinj : Set.InjOn Nat.primeFactors (E : Set ℕ) := by
    intro e he f hf h
    simpa only [prod e he,prod f hf] using congrArg (fun v : Finset ℕ => ∏ p ∈ v, p) h
  refine ⟨c,hc,E.image Nat.primeFactors,by rwa [card_image_of_injOn hinj],?_,?_⟩
  · intro v hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    have h := hpiece e he
    refine ⟨Nat.nonempty_primeFactors.mpr h.large,h.size,by rw [prod e he]; exact h.selected,?_⟩
    intro p hp
    obtain ⟨hp',hd,hne⟩ := Nat.mem_primeFactors.mp hp
    refine ⟨hp',h.clean p hp' hd,?_,?_⟩
    · rw [Real.rpow_def_of_pos hM,mul_comm]
      exact h.rough p hp' hd
    · simpa only [exp_log hM] using (Nat.cast_le.mpr
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd)).trans h.bound
  · intro v hv w hw hne
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hw
    have h := hsep e he f hf (fun heq => hne (congrArg _ heq))
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact hp.coprime_iff_not_dvd.mp (h.of_dvd_left hd) (Nat.mem_primeFactors.mp hp').2.1
end
end E257.Pool
end

/- Seed257 -/
section
namespace E257.Pool
open Finset Real Filter
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {R t₀ t a v : ℕ} {M η : ℝ} {E : Finset ℕ}

theorem free_mul {x y : ℕ} (hx : freePart P x) (hy : freePart P y) (hc : Nat.Coprime x y) :
    freePart P (x*y) := by
  refine ⟨(Nat.squarefree_mul hc).mpr ⟨hx.1,hy.1⟩,fun p hp hd => ?_⟩
  exact (hp.dvd_mul.mp hd).elim (hx.2 _ hp) (hy.2 _ hp)

theorem free_one (P : Scale) : freePart P 1 :=
  ⟨squarefree_one,fun _ hp hd => (hp.not_dvd_one hd).elim⟩

theorem collect (hp : ∀ e ∈ E, 0 < e ∧ freePart P e ∧ Ω e ≤ t₀)
    (hs : Separated E) :
    let v := ∏ e ∈ E, e
    0 < v ∧ freePart P v ∧ Ω v ≤ t₀*E.card := by
  induction E using Finset.induction_on with
  | empty => simpa using free_one P
  | @insert e E he ih =>
    have h1 := hp e (mem_insert_self _ _)
    have h2 := ih (fun i hi => hp i (mem_insert_of_mem hi))
      (fun i hi j hj => hs i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    have hc : e.Coprime (∏ i ∈ E, i) := Nat.Coprime.prod_right
      fun i hi => hs e (mem_insert_self _ _) i (mem_insert_of_mem hi)
        (by rintro rfl; contradiction)
    dsimp only
    rw [prod_insert he,Ω_mul h1.1 h2.1,card_insert_of_notMem he,mul_add,mul_one,add_comm
      (t₀*E.card)]
    exact ⟨Nat.mul_pos h1.1 h2.1,free_mul h1.2.1 h2.2.1 hc,Nat.add_le_add h1.2.2 h2.2.2⟩

structure Seed (A : Set ℕ) (P : Scale) (R t₀ t a v : ℕ) : Prop where
  pos : 0 < a
  small : a ≤ R
  nz : 0 < v
  free : freePart P v
  budget : Ω v ≤ t₀*t
  bound : (v:ℝ)^2 ≤ exp (log P.X/300)
  many : ∀ y : ℕ, 0 < y → a*v ∣ y → (t:ℝ) ≤ F A y

theorem make_seed (hm : 1 < M) (hη : 0 < η) (hZ : P.Z ≤ M^(η/3))
    (hsize : (3*M)^(2*t) ≤ exp (log P.X/300)) (ha : a ∈ Icc 1 R)
    (he : t ≤ E.card) (hp : ∀ e ∈ E, Piece A P.banned R t₀ η (log M) a e)
    (hs : Separated E) : ∃ v, Seed A P R t₀ t a v := by
  have hm0 := zero_lt_one.trans hm
  obtain ⟨ha,ha'⟩ := mem_Icc.mp ha
  obtain ⟨G,hG,hcard⟩ := exists_subset_card_eq he
  let v := ∏ e ∈ G, e
  have hp' (e) (h : e ∈ G) : 0 < e ∧ freePart P e ∧ Ω e ≤ t₀ := by
    have h1 := hp e (hG h)
    have h0 : 0 < e := Nat.zero_lt_of_lt h1.large
    have h2 : e.primeFactors.card = Ω e := List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList h0.ne').mp h1.squarefree)
    refine ⟨h0,⟨h1.squarefree,fun p hpr hd => ⟨?_,h1.clean p hpr hd⟩⟩,h2 ▸ h1.size⟩
    have hl := hZ.trans (Real.rpow_le_rpow_of_exponent_le hm.le (by linarith : η/3 ≤ η))
    rw [Real.rpow_def_of_pos hm0,mul_comm] at hl
    exact hl.trans_lt (h1.rough p hpr hd)
  obtain ⟨hv,hfree,hb⟩ := collect hp' (fun i hi j hj => hs i (hG hi) j (hG hj))
  rw [hcard] at hb
  refine ⟨v,ha,ha',hv,hfree,hb,?_,?_⟩
  · have hu : (v:ℝ) ≤ (3*M)^t := by
      rw [show (v:ℝ) = ∏ e ∈ G, (e:ℝ) by rw [← Nat.cast_prod]]
      refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (g:=fun _ => 3*M) ?_).trans ?_
      · intro e he
        simpa only [exp_log hm0] using (hp e (hG he)).bound
      · rw [prod_const,hcard]
    rw [mul_comm 2 t,pow_mul] at hsize
    exact (pow_le_pow_left₀ (by positivity) hu _).trans hsize
  · intro y hy hd
    have hsub : G.image (fun e => a*e) ⊆ y.divisors.filter (· ∈ A) := by
      apply image_subset_iff.mpr
      intro e he
      have h1 : e ∣ v := dvd_prod_of_mem _ he
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨(Nat.mul_dvd_mul_left _ h1).trans hd,hy.ne'⟩,(hp e (hG he)).selected⟩
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left ha h),hcard] at h1
    have hf : F A y = ((y.divisors.filter (· ∈ A)).card:ℤ) := by simp [F,wt]
    rw [hf,Int.cast_natCast]
    exact_mod_cast h1
end
end E257.Pool
end

/- Diagonal257 -/
section
namespace E257
open Finset
open scoped Classical
noncomputable section
variable {P : Scale} {A : Set ℕ} {a n d e : ℕ}

/-- Products of at most s elements taken from S. -/
def products (S : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | s+1 => ((insert 1 S) ×ˢ products S s).image (fun z => z.1*z.2)

theorem products_card (S : Finset ℕ) (s : ℕ) :
    (products S s).card ≤ (S.card+1)^s := by
  induction s with
  | zero => simp [products]
  | succ s ih =>
    rw [products,pow_succ']
    exact card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul (card_insert_le _ _) ih)

theorem products_mem {S V : Finset ℕ} (hs : V ⊆ S) {s : ℕ} (hv : V.card ≤ s) :
    (∏ p ∈ V, p) ∈ products S s := by
  induction s generalizing V with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hv)
    simp [he,products]
  | succ s ih =>
    rw [products]
    by_cases h : V.Nonempty
    · obtain ⟨p,hp⟩ := h
      have h1 := ih ((erase_subset p V).trans hs) (by rw [card_erase_of_mem hp]; omega)
      exact mem_image.mpr ⟨(p,_),mem_product.mpr ⟨mem_insert_of_mem (hs hp),h1⟩,mul_prod_erase V (fun p => p) hp⟩
    · have h1 := ih hs (by rw [not_nonempty_iff_eq_empty.mp h,card_empty]; omega)
      exact mem_image.mpr ⟨(1,_),mem_product.mpr ⟨mem_insert_self _ _,h1⟩,one_mul _⟩

theorem divisor_budget (hg : Good P n a) (hnow : ¬Witness A P)
    (hd : d ∣ n) (ha : d ∈ A) (hn : ¬d ∣ a) : d.primeFactors.card ≤ P.s := by
  by_contra! h
  obtain ⟨e,he,hsq,hpr⟩ := hg.split
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hg.nz hd
  have hc : a ≠ 0 := by intro H; exact hg.nz (by rw [he,H,zero_mul])
  obtain ⟨u,r,hu,hr,hur⟩ := Nat.dvd_mul.mp (he ▸ hd : d ∣ a * e)
  have hr0 : r ≠ 0 := by intro H; exact hd0 (by rw [← hur,H,mul_zero])
  have hr1 : r ≠ 1 := by intro H; apply hn; rw [← hur,H,mul_one]; exact hu
  apply hnow
  refine ⟨d,ha,le_trans ?_ hg.size,h,List.toFinset_card_le _,le_trans ?_ hg.budget,
    u,r,hur.symm,le_trans ?_ hg.small,by omega,hsq.squarefree_of_dvd hr,?_⟩
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hg.nz) hd
  · exact_mod_cast (Nat.primeFactorsList_sublist_of_dvd hd hg.nz).length_le
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hc) hu
  · exact fun q hq hqr => hpr q hq (hqr.trans hr)

/-- The small divisor can be encoded separately. We allow tau(a) times
    the number of large parts, sufficient since a is bounded. -/
theorem diagonal_cap (hg : Good P n a) (hnow : ¬Witness A P) (ha : a ≤ d) :
    (F A n:ℝ) ≤ d * (P.U + 1)^P.s := by
  obtain ⟨e,he,hsq,_⟩ := hg.split
  have hc : a ≠ 0 := by intro H; exact hg.nz (by rw [he,H,zero_mul])
  let T := products n.primeFactors P.s
  have hs : n.divisors.filter (· ∈ A) ⊆
      (a.divisors ×ˢ T).image (fun z => z.1*z.2) := by
    intro k hk
    obtain ⟨hk,hkA⟩ := mem_filter.mp hk
    have hkn := (Nat.mem_divisors.mp hk).1
    by_cases hka : k ∣ a
    · have h1 : 1 ∈ T := by
        simpa using (products_mem (S:=n.primeFactors) (V:=∅) (empty_subset _) (s:=P.s) (by simp))
      exact mem_image.mpr ⟨(k,1),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hka,hc⟩,h1⟩,mul_one k⟩
    have hb := divisor_budget hg hnow hkn hkA hka
    obtain ⟨u,v,hu,hv,huv⟩ := Nat.dvd_mul.mp (he ▸ hkn : k ∣ a*e)
    have hv' : v ∣ k := huv ▸ dvd_mul_left _ _
    have hk0 := ne_zero_of_dvd_ne_zero hg.nz hkn
    have hsub := Nat.primeFactors_mono hv' hk0
    have ht := products_mem (hsub.trans (Nat.primeFactors_mono hkn hg.nz))
      ((card_le_card hsub).trans hb)
    rw [Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hv)] at ht
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,hc⟩,ht⟩,huv⟩
  have h1 := (card_le_card hs).trans card_image_le
  rw [card_product] at h1
  have h2 := h1.trans (Nat.mul_le_mul_left _ (products_card n.primeFactors P.s))
  have hf : F A n = ((n.divisors.filter (· ∈ A)).card:ℤ) := by simp [F,wt]
  rw [hf,Int.cast_natCast]
  refine (Nat.cast_le.mpr h2).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have h3 : (n.primeFactors.card:ℝ) ≤ P.U :=
    le_trans (Nat.cast_le.mpr (List.toFinset_card_le _)) hg.budget
  exact mul_le_mul ((Sieve.tau_le_self a).trans (by exact_mod_cast ha))
    (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
end
end E257
end

/- Pin257 -/
section
namespace E257.CRT
open Finset Real
open scoped Classical
noncomputable section
variable {v W r r' y : ℕ} {x z : ℤ} {Z : ℝ}

def Pin (W r v r' : ℕ) (z : ℤ) : Prop :=
  r' ≡ r [MOD W] ∧ (r':ℤ) ≡ (v:ℤ)-z [ZMOD ((v^2:ℕ):ℤ)]

theorem pin_exists (h : W.Coprime v) (hv : 0 < v) (r : ℕ) (z : ℤ) :
    ∃ r', Pin W r v r' z :=
  two_classes (h.pow_right 2) (pow_pos hv 2) r (v-z)

theorem rough_coprime (h : Sieve.rough Z v) {n : ℕ} (hn : 0 < n) (hs : (n:ℝ) ≤ Z) :
    v.Coprime n := by
  apply Nat.coprime_of_dvd
  intro p hp hd hpn
  exact (h p hp hd).not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd hn hpn)).trans hs)

theorem Pin.previous (h : Pin W r v r' z) (hy : At r' (W*v^2) y x) : At r W y x :=
  (hy.of_dvd (dvd_mul_right _ _)).change h.1 (Int.ModEq.refl _)

theorem Pin.signal (h : Pin W r v r' z) (hy : At r' (W*v^2) y z) :
    Nat.gcd y (v^2) = v := by
  have h1 := hy.of_dvd (dvd_mul_left (v^2) W)
  have h2 := Int.ModEq.trans h1 (h.2.add (Int.ModEq.refl z))
  rw [sub_add_cancel] at h2
  rw [(Int.natCast_modEq_iff.mp h2).gcd_eq]
  exact Nat.gcd_eq_left (dvd_pow_self _ (by decide))

theorem Pin.other (h : Pin W r v r' z) (hy : At r' (W*v^2) y x)
    (hr : Sieve.rough Z v) (hne : x ≠ z) (hs : ((x-z).natAbs:ℝ) ≤ Z) :
    Nat.gcd y (v^2) = 1 := by
  have h1 := hy.of_dvd (dvd_mul_left (v^2) W)
  have h2 := Int.ModEq.trans h1 (h.2.add (Int.ModEq.refl x))
  have h3 := Int.modEq_iff_dvd.mp h2.symm
  have h4 : (v:ℤ) ∣ (y:ℤ)-(x-z) := by
    rw [Nat.cast_pow] at h3
    have h5 := (dvd_pow_self (v:ℤ) (by decide : (2:ℕ) ≠ 0)).trans h3
    convert dvd_add h5 (dvd_refl (v:ℤ)) using 1; ring
  have hc := rough_coprime hr (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) hs
  have h6 := Stage.shifted_coprime h4 hc
  rw [sub_add_cancel,Int.natAbs_natCast] at h6
  exact square_absent h6
end
end E257.CRT

namespace E257.Box
open Finset Real CRT
open scoped Classical
noncomputable section
variable {K H s R a v r' y j : ℕ} {β : ℝ} {P : Scale}

def inserted (u : Tables K H s R a β) (c i : u.t.Idx) (j v : ℕ) :=
  if i = c ∧ j = K+1 then v else 1

theorem Tables.difference (u : Tables K H s R a β) (c i : u.t.Idx)
    (hj : 1 ≤ j) (hj' : j ≤ H) :
    ((u.t.h i j-u.t.h c (K+1)).natAbs:ℝ) ≤ 2*exp (3*(H:ℝ)^14) := by
  have h1 := Nat.cast_le (α:=ℝ) |>.mpr (Int.natAbs_sub_le (u.t.h i j) (u.t.h c (K+1)))
  rw [Nat.cast_add] at h1
  linarith [u.shifts i j hj hj',u.shifts c (K+1) (by omega) u.room]

theorem Tables.gcd_pin (u : Tables K H s R a β) (c i : u.t.Idx)
    (hp : Pin u.t.W u.t.r v r' (u.t.h c (K+1)))
    (hr : freePart P v) (hs : 2*exp (3*(H:ℝ)^14) ≤ P.Z)
    (hj : 1 ≤ j) (hj' : j ≤ H) (hy : At r' (u.t.W*v^2) y (u.t.h i j)) :
    Nat.gcd y (v^2) = inserted u c i j v ∧ Spare (v^2) (Nat.gcd y (v^2)) := by
  unfold inserted
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    rw [hp.signal hy]
    exact ⟨rfl,Spare.square _⟩
  · rename_i h
    have hne : u.t.h i j ≠ u.t.h c (K+1) := by
      intro he
      obtain ⟨h1,h2⟩ := u.t.unique _ _ _ _ le_rfl u.room hj hj' he.symm
      exact h ⟨h1.symm,h2.symm⟩
    rw [hp.other hy (fun p hp hd => (hr.2 p hp hd).1) hne ((u.difference c i hj hj').trans hs)]
    exact ⟨rfl,Spare.one _⟩
end
end E257.Box
end

/- Grid257 -/
section
namespace E257
open Finset Real CRT Box
open scoped Classical
noncomputable section

structure Grid (A : Set ℕ) (P : Scale) (K H R t₀ t : ℕ) (β : ℝ) where
  a : ℕ
  v : ℕ
  tab : Tables K H P.s R a β
  seed : Pool.Seed A P R t₀ t a v
  large : 2*exp (3*(H:ℝ)^14) ≤ P.Z
  tiny : exp ((H:ℝ)^14) ≤ P.X^(1/P.U^2)

namespace Grid
variable {A : Set ℕ} {P : Scale} {K H R t₀ t j y : ℕ} {β : ℝ}
variable (g : Grid A P K H R t₀ t β)
abbrev N := Fintype.card g.tab.t.Idx
abbrev I := Fin g.N
def idx := (Fintype.equivFin g.tab.t.Idx).symm
def D (i : g.I) := speed (g.tab.t.lab (g.idx i)) P.s
def h (i : g.I) := g.tab.t.h (g.idx i)
def lab (i : g.I) := g.tab.t.lab (g.idx i)
def W := g.tab.t.W * g.v^2
def inserted (c i : g.I) (j : ℕ) := Box.inserted g.tab (g.idx c) (g.idx i) j g.v

theorem npos : 0 < g.N := g.tab.t.pos
theorem modpos : 0 < g.W := Nat.mul_pos g.tab.t.modpos (pow_pos g.seed.nz _)
theorem track (i : g.I) :
    Track K H P.s g.tab.t.W g.tab.t.r (fun j => Nat.gcd (g.tab.r₀+j) g.tab.W₀) (g.lab i) (g.h i) :=
  g.tab.t.track _
theorem dvd (i : g.I) : g.D i ∣ g.tab.t.W := (g.track i).speed_dvd
theorem dpos (i : g.I) : 0 < g.D i := Nat.pos_of_dvd_of_pos (g.dvd i) g.tab.t.modpos
theorem dle (i : g.I) : g.D i ≤ g.tab.t.W := Nat.le_of_dvd g.tab.t.modpos (g.dvd i)
theorem shift (i : g.I) (j : ℕ) : g.h i j = g.h i 0 + (g.D i:ℤ)*j := (g.track i).affine _
theorem WZ : (g.tab.t.W:ℝ) ≤ P.Z := by
  have h1 := exp_le_exp.mpr (show (H:ℝ)^14 ≤ 3*(H:ℝ)^14 by
    linarith [show 0 ≤ (H:ℝ)^14 by positivity])
  exact g.tab.modsize.trans (h1.trans
    ((le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ) ≤ 2)).trans g.large))
theorem cop : Nat.Coprime g.tab.t.W g.v :=
  (rough_coprime (fun p hp hd => (g.seed.free.2 p hp hd).1) g.tab.t.modpos g.WZ).symm
theorem labels (i : g.I) : Labels P (g.lab i) := by
  refine ⟨(g.track i).independent,fun l hl p _ hd => ?_⟩
  have h1 := (hd.trans (lab_dvd hl (g.lab i))).trans (g.dvd i)
  exact (Nat.cast_le.mpr (Nat.le_of_dvd g.tab.t.modpos h1)).trans g.WZ

theorem pin_class (c : g.I) :
    ∃ r, Pin g.tab.t.W g.tab.t.r g.v r (g.h c (K+1)) :=
  pin_exists g.cop g.seed.nz _ _
def r (c : g.I) := (g.pin_class c).choose
theorem pin (c : g.I) : Pin g.tab.t.W g.tab.t.r g.v (g.r c) (g.h c (K+1)) :=
  (g.pin_class c).choose_spec

def core (i : g.I) (j : ℕ) :=
  Nat.gcd (At.exists g.tab.t.modpos g.tab.t.r (g.h i j)).choose g.tab.t.W

theorem core_eq {c i : g.I} (hy : At (g.r c) g.W y (g.h i j)) :
    Nat.gcd y g.tab.t.W = g.core i j :=
  ((g.pin c).previous hy).same (At.exists g.tab.t.modpos g.tab.t.r (g.h i j)).choose_spec

theorem core_base {c i : g.I} (hy : At (g.r c) g.W y (g.h i j)) :
    Nat.gcd y g.tab.W₀ = Nat.gcd (g.tab.r₀+j) g.tab.W₀ := by
  have h1 := g.tab.t.prev (g.idx i) j y ((g.pin c).previous hy)
  exact h1.same (by unfold At; rw [Nat.cast_add])

theorem factors {c i : g.I} (hy : At (g.r c) g.W y (g.h i j))
    (hj : 1 ≤ j) (hj' : j ≤ H) :
    Spare g.W (Nat.gcd y g.W) ∧ Nat.gcd y g.W = g.core i j*g.inserted c i j ∧
    ∃ q : ℕ, g.core i j = g.D i*q ∧ q.Coprime (g.D i) ∧
      (K+1 ≤ j → q = Nat.gcd (g.tab.r₀+j) g.tab.W₀) := by
  obtain ⟨h1,hq⟩ := (g.track i).exactGcd j hj hj' _ ((g.pin c).previous hy)
  obtain ⟨h2,h3⟩ := g.tab.gcd_pin (g.idx c) (g.idx i) (g.pin c) g.seed.free g.large hj hj' hy
  have h4 := g.core_eq hy
  rw [h4] at hq
  rw [W,(g.cop.pow_right 2).gcd_mul]
  exact ⟨h1.mul h3 (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _),
    congrArg₂ (· * ·) h4 h2,hq⟩

theorem ins_diag (c : g.I) : g.inserted c c (K+1) = g.v := by
  simp [inserted,Box.inserted]
theorem ins_off (c i : g.I) (ho : i ≠ c ∨ j ≠ K+1) : g.inserted c i j = 1 := by
  unfold inserted Box.inserted
  exact if_neg (fun h => ho.elim (fun h1 => h1 (g.idx.injective h.1)) (fun h1 => h1 h.2))

theorem ins_dvd (c i : g.I) (j : ℕ) : g.inserted c i j ∣ g.v := by
  unfold inserted Box.inserted
  split <;> simp
end Grid
end
end E257
end

/- Code257 -/
section
namespace E257.Grid
open Finset Box
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {K H R t₀ t j l : ℕ} {β : ℝ}
variable (g : Grid A P K H R t₀ t β)

def rankCount := g.N / (K+1)^8
def sig (j l : ℕ) (i : g.I) := signature (g.lab i) l (g.h i (j+1))

theorem sig_count (hj : j < K) (hl : l < P.s) :
    (univ.image (g.sig j l)).card ≤ g.rankCount := by
  have h1 := g.tab.t.few l hl (j+1) (by omega) hj
  have hs : univ.image (g.sig j l) ⊆ univ.image (fun i =>
      signature (g.tab.t.lab i) l (g.tab.t.h i (j+1))) := by
    apply image_subset_iff.mpr
    exact fun i _ => mem_image.mpr ⟨g.idx i,mem_univ _,rfl⟩
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (card_le_card hs)).trans h1

theorem rank_pos (hs : 0 < P.s) : 0 < g.rankCount := by
  let i : g.I := ⟨0,g.npos⟩
  have hK := g.tab.big
  exact (card_pos.mpr ⟨g.sig 0 0 i,mem_image_of_mem _ (mem_univ _)⟩).trans_le
    (g.sig_count (by omega) hs)

theorem rank_budget (hs : 0 < P.s) : 2*(1+K*P.s*g.rankCount) ≤ g.N := by
  have hK := g.tab.big
  have h1 : P.s ≤ K := by
    have h2 := Real.log_le_self (by positivity : (0:ℝ) ≤ K)
    exact Nat.cast_le.mp (by linarith [g.tab.length] : (P.s:ℝ) ≤ K)
  have h3 : (K+1)^3 ≤ (K+1)^8 := Nat.pow_le_pow_right (by omega) (by decide)
  have h4 : 2+2*K*P.s ≤ (K+1)^3 := by
    nlinarith [Nat.mul_le_mul_left K h1,show 0 ≤ K^3 by positivity]
  have h5 := Nat.mul_le_mul_right g.rankCount (h4.trans h3)
  have h6 : (K+1)^8 * g.rankCount ≤ g.N := Nat.mul_div_le _ _
  linarith [h5.trans h6,g.rank_pos hs]

theorem encoder (hs : 0 < P.s) :
    ∃ code : ℕ → ℕ → g.I → Fin g.rankCount,
      ∀ j < K, ∀ l < P.s, ∀ i i', code j l i = code j l i' →
        g.h i (j+1) = g.h i' (j+1) ∧ ∀ u ≠ l, g.lab i u = g.lab i' u := by
  have aux (j l : ℕ) : ∃ f : g.I → Fin g.rankCount, j < K → l < P.s →
      ∀ i i', f i = f i' → g.sig j l i = g.sig j l i' := by
    by_cases h : j < K ∧ l < P.s
    · let S := univ.image (g.sig j l)
      let p (i : g.I) : ↥S := ⟨g.sig j l i,mem_image_of_mem _ (mem_univ _)⟩
      have hn : Fintype.card ↥S ≤ g.rankCount := by
        rw [Fintype.card_coe]; exact g.sig_count h.1 h.2
      let e := Fintype.equivFin ↥S
      exact ⟨fun i => Fin.castLE hn (e (p i)),fun _ _ _ _ he =>
        congrArg Subtype.val (e.injective (Fin.castLE_injective hn he))⟩
    exact ⟨fun _ => ⟨0,g.rank_pos hs⟩,fun hj hl => (h ⟨hj,hl⟩).elim⟩
  choose code hc using aux
  refine ⟨code,fun j hj l hl i i' he => ?_⟩
  have h := hc j l hj hl i i' he
  refine ⟨congrArg Prod.snd h,fun u hu => ?_⟩
  have h1 := congrFun (congrArg Prod.fst h) u
  simpa only [sig,signature,patch,if_neg hu] using h1

theorem lab_pos (i : g.I) (hl : l < P.s) : 0 < g.lab i l :=
  Nat.pos_of_dvd_of_pos (lab_dvd hl (g.lab i)) (g.dpos i)

theorem prefix_pos (i : g.I) (hl : l ≤ P.s) : 0 < speed (g.lab i) l :=
  prod_pos fun _ hi => g.lab_pos i ((mem_range.mp hi).trans_le hl)

theorem same_prefix (i i' : g.I) (hl : l < P.s) (hlabs : ∀ u ≠ l, g.lab i u = g.lab i' u)
    {m m' : ℕ} (he : g.D i * m = g.D i' * m') :
    speed (g.lab i) (l+1) * m = speed (g.lab i') (l+1) * m' := by
  let E := Ico (l+1) P.s
  have h1 : (∏ u ∈ E, g.lab i u) = ∏ u ∈ E, g.lab i' u :=
    prod_congr rfl fun u hu => hlabs u (by have := (mem_Ico.mp hu).1; omega)
  have h2 : 0 < ∏ u ∈ E, g.lab i' u := prod_pos fun _ hu => g.lab_pos _ (mem_Ico.mp hu).2
  apply Nat.eq_of_mul_eq_mul_right h2
  rw [mul_right_comm _ m,mul_right_comm _ m']
  change (∏ u ∈ range (l+1), g.lab i u)*(∏ u ∈ E, g.lab i' u)*m = _
  conv_lhs => rw [← h1]
  unfold E speed
  rw [prod_range_mul_prod_Ico _ hl,prod_range_mul_prod_Ico _ hl]
  exact he
end
end E257.Grid
end

/- Progression257 -/
section
namespace E257.CRT
open Finset Real
noncomputable section
variable {X : ℝ} {W : ℕ}

theorem progression (hX : 100 ≤ X) (hw : 0 < W)
    (hsize : 3*W*exp (98*log X/100) ≤ X) (r : ℕ) :
    ∃ a n : ℕ, a ≡ r [MOD W] ∧ X < a ∧ exp (98*log X/100) ≤ (n:ℝ) ∧
      ∀ z < n, ((a+W*z:ℕ):ℝ) ≤ 2*X := by
  let b := ⌊X/W⌋₊
  have hx : 0 < X := by linarith
  have h1 : (0:ℝ) < W := by exact_mod_cast hw
  have h2 : X < ((b:ℝ)+1)*W := (div_lt_iff₀ h1).mp (Nat.lt_floor_add_one _)
  have h3 : (b:ℝ)*W ≤ X := (le_div_iff₀ h1).mp (Nat.floor_le (by positivity))
  have h4 : ((r%W:ℕ):ℝ) < W := by exact_mod_cast Nat.mod_lt r hw
  have h5 : 1 ≤ exp (98*log X/100) :=
    one_le_exp (by have := log_nonneg (show 1 ≤ X by linarith); positivity)
  have h6 : (b:ℝ) ≥ 2 := by
    apply le_of_mul_le_mul_right _ h1
    linarith [mul_le_mul_of_nonneg_left h5 h1.le]
  have h7 : 2 ≤ b := by exact_mod_cast h6
  refine ⟨r%W+W*(b+1),b-1,?_,?_,?_,?_⟩
  · have h8 : r%W ≡ r [MOD W] := Nat.mod_mod _ _
    simpa only [add_zero] using h8.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right W (b+1)))
  · push_cast; linarith [Nat.cast_nonneg (α:=ℝ) (r%W)]
  · rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]
    apply le_of_mul_le_mul_right _ h1
    linarith [mul_le_mul_of_nonneg_left h5 h1.le]
  · intro z hz
    have h8 : (z:ℝ)+2 ≤ b := by exact_mod_cast (by omega : z+2 ≤ b)
    push_cast
    linarith [mul_le_mul_of_nonneg_left h8 h1.le]

theorem signed_shift {a D : ℕ} {h : ℕ → ℤ} (hx : 100 ≤ X) (ha : X < a)
    (hd : (D:ℝ) ≤ √X) (hh : ((h 1).natAbs:ℝ) ≤ √X)
    (he : ∀ j : ℕ, h j = h 0 + (D:ℤ)*j) :
    ∃ b : ℕ, 0 < b ∧ (b:ℤ) = a+h 0 ∧ (b:ℝ) ≤ a+√X := by
  have hx0 : 0 ≤ X := by linarith
  have h0 : 2*√X < X := by nlinarith [sq_sqrt hx0]
  have h1 : (h 1).natAbs + D < a := by
    exact_mod_cast (by linarith : ((h 1).natAbs:ℝ) + D < a)
  have h2 := he 1
  push_cast at h2
  have h3 : 0 < (a:ℤ)+h 0 := by omega
  refine ⟨(a+h 0).toNat,by omega,Int.toNat_of_nonneg h3.le,?_⟩
  have h4 : (a+h 0).toNat ≤ a + (h 1).natAbs := by omega
  exact (Nat.cast_le.mpr h4).trans (by push_cast; linarith)
end
end E257.CRT
end

/- Core257 -/
section
namespace E257
open Finset Real CRT Box
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {K H R t₀ t j y : ℕ} {β : ℝ}

def factorCost (s N t₀ t : ℕ) := 800000*s*N^2 + 2*(t₀*t)
def initialCost (R K : ℕ) := (linear R (K+1) (K+1))^2

namespace Grid
variable (g : Grid A P K H R t₀ t β) {i c : g.I}

theorem decomposition (hy : At (g.r c) g.W y (g.h i j)) :
    ∃ u v : ℕ, Nat.gcd y g.W = u*v ∧ 0 < u ∧ 0 < v ∧
      u ≤ (linear R (K+1) j)^2 ∧ Ω v ≤ factorCost P.s g.N t₀ t := by
  obtain ⟨Y,hY,hco,hb⟩ := g.tab.t.growth
  have hv := g.seed.nz
  have hYp : 0 < Y := Nat.pos_of_dvd_of_pos (hY ▸ dvd_mul_left _ _) g.tab.t.modpos
  have u0 := Nat.gcd_pos_of_pos_right y (Nat.zero_lt_of_lt g.tab.positive)
  have v0 := Nat.gcd_pos_of_pos_right y hYp
  have w0 := Nat.gcd_pos_of_pos_right y (pow_pos hv 2)
  refine ⟨Nat.gcd y g.tab.W₀,Nat.gcd y Y * Nat.gcd y (g.v^2),?_,u0,
    Nat.mul_pos v0 w0,?_,?_⟩
  · rw [W,(g.cop.pow_right 2).gcd_mul,hY,hco.gcd_mul,mul_assoc]
  · rw [g.core_base hy]
    exact g.tab.init.growth j
  · rw [Ω_mul v0 w0]
    refine Nat.add_le_add ((Ω_mono (Nat.gcd_dvd_right _ _) hYp).trans hb) ?_
    refine (Ω_mono (Nat.gcd_dvd_right _ _) (pow_pos hv 2)).trans ?_
    rw [Ω_square hv]
    exact Nat.mul_le_mul_left _ g.seed.budget

theorem gcd_length (hy : At (g.r c) g.W y (g.h i j)) (hj : j ≤ K+1) :
    Ω (Nat.gcd y g.W) ≤ initialCost R K + factorCost P.s g.N t₀ t := by
  obtain ⟨u,v,he,hp,hv,hu,hb⟩ := g.decomposition hy
  rw [he,Ω_mul hp hv]
  refine Nat.add_le_add ((Nat.lt_two_pow_self.le.trans (pow_Ω hp)).trans (hu.trans ?_)) hb
  unfold initialCost linear
  gcongr

theorem gcd_tau (hy : At (g.r c) g.W y (g.h i j)) :
    Sieve.tau (Nat.gcd y g.W) ≤ (linear R (K+1) j:ℝ)^2 * 2^factorCost P.s g.N t₀ t := by
  obtain ⟨u,v,he,hp,hv,hu,hb⟩ := g.decomposition hy
  rw [he]
  refine (Sieve.tau_mul _ _).trans ?_
  exact mul_le_mul ((Sieve.tau_le_self _).trans (by exact_mod_cast hu))
    ((tau_pow hv).trans (pow_le_pow_right₀ (by norm_num) hb))
    (by unfold Sieve.tau; positivity) (by positivity)

def rem (g : Grid A P K H R t₀ t β) (y : ℕ) := y / Nat.gcd y g.W

theorem gcd_rem (g : Grid A P K H R t₀ t β) (y : ℕ) :
    y = Nat.gcd y g.W * g.rem y := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm

theorem rem_cop (hy : At (g.r c) g.W y (g.h i j)) (hj : 1 ≤ j) (hj' : j ≤ H) :
    (g.rem y).Coprime g.W := (g.factors hy hj hj').1.coprime g.modpos

theorem big_part (hy : At (g.r c) g.W y (g.h i j)) (hj : 1 ≤ j) (hj' : j ≤ H)
    (hf : freePart P (g.rem y)) : freePart P (g.inserted c i j*g.rem y) := by
  have hi := g.ins_dvd c i j
  have h1 : freePart P (g.inserted c i j) :=
    ⟨g.seed.free.1.squarefree_of_dvd hi,fun p hp hd => g.seed.free.2 p hp (hd.trans hi)⟩
  exact Pool.free_mul h1 hf ((g.rem_cop hy hj hj').symm.of_dvd_left
    ((hi.trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))).trans (dvd_mul_left _ _)))

theorem good (hy : At (g.r c) g.W y (g.h i j)) (hj : 1 ≤ j) (hj' : j ≤ K+1)
    (hp : 0 < y) (hs : (y:ℝ) ≤ 3*P.X) (hb : (Ω y:ℝ) ≤ P.U) (hf : freePart P (g.rem y)) :
    Good P y (g.core i j) := by
  have hjH := hj'.trans g.tab.room
  refine ⟨hp.ne',hs,hb,?_,_,?_,g.big_part hy hj hjH hf⟩
  · have hd := Nat.le_of_dvd g.tab.t.modpos (Nat.gcd_dvd_right y g.tab.t.W)
    rw [g.core_eq hy] at hd
    exact (Nat.cast_le.mpr hd).trans (g.tab.modsize.trans g.tiny)
  · have hh := g.gcd_rem y
    rw [(g.factors hy hj hjH).2.1,mul_assoc] at hh
    exact hh

theorem value_late (hy : At (g.r c) g.W y (g.h i j)) (hj : K+1 ≤ j) (hj' : j ≤ H)
    {n : ℕ} (he : y = g.D i*n) :
    n = Nat.gcd (g.tab.r₀+j) g.tab.W₀ * (g.inserted c i j*g.rem y) := by
  obtain ⟨_,h1,q,hq,_,hq'⟩ := g.factors hy (by omega) hj'
  have h2 := g.gcd_rem y
  rw [h1,hq,hq' hj,mul_assoc,mul_assoc] at h2
  exact Nat.eq_of_mul_eq_mul_left (g.dpos i) (he.symm.trans h2)
end Grid
end
end E257
end

/- Draw257 -/
section
namespace E257.Grid
open Finset Real CRT Box Sieve
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {K H R t₀ t j x z : ℕ} {β : ℝ}
variable {g : Grid A P K H R t₀ t β}

structure Draw (g : Grid A P K H R t₀ t β) (c : g.I) where
  count : ℕ
  a : g.I → ℕ → ℕ
  m : g.I → ℕ → ℕ
  S : Finset ℕ
  col : Column S (log P.X) g.N count g.W a
  residue : ∀ i j z, At (g.r c) g.W (val (a i j) g.W z) (g.h i j)
  identity : ∀ i j z, val (a i j) g.W z = g.D i*(m i z+j)
  coherent : ∀ i i' j, g.h i j = g.h i' j → a i j = a i' j
  bounded : ∀ i (j : ℕ), 1 ≤ j → (j:ℝ) ≤ √P.X → Bounded S (log P.X) (a i j) g.W
  small : ∀ i, ∀ z ∈ S, (m i z:ℝ) ≤ 3*P.X

namespace Draw
variable {c : g.I} (d : Draw g c)
def y (i : g.I) (j z : ℕ) := val (d.a i j) g.W z

theorem gcd_y (i : g.I) (j z : ℕ) :
    Nat.gcd (d.y i j z) g.W = Nat.gcd (d.a i j) g.W := Nat.gcd_add_mul_left_left _ _ _

theorem reduced (i : g.I) (j z : ℕ) :
    quotient (d.a i j) g.W z = g.rem (d.y i j z) := by rw [rem,d.gcd_y]; rfl

theorem cop (i : g.I) (hj : 1 ≤ j) (hj' : j ≤ H) (z : ℕ) :
    (quotient (d.a i j) g.W z).Coprime g.W := by
  rw [d.reduced]
  exact g.rem_cop (d.residue i j z) hj hj'

theorem signal {i : g.I} (hj : K+1 ≤ j) (hj' : j ≤ H) (z : ℕ) :
    d.m i z+j = Nat.gcd (g.tab.r₀+j) g.tab.W₀ *
      (g.inserted c i j * quotient (d.a i j) g.W z) := by
  rw [d.reduced]
  exact g.value_late (d.residue i j z) hj hj' (d.identity i j z)

theorem diagonal (z : ℕ) :
    d.m c z+K+1 = g.a * (g.v * g.rem (d.y c (K+1) z)) := by
  rw [add_assoc,d.signal (le_refl _) g.tab.room,g.ins_diag,g.tab.init.signal,d.reduced]

theorem diag_lower (z : ℕ) : (t:ℝ) ≤ F A (d.m c z+K+1) := by
  apply g.seed.many _ (by omega)
  rw [d.diagonal,← mul_assoc]
  exact dvd_mul_right _ _

theorem diag_upper (hn : ¬Witness A P) (z : ℕ)
    (hg : Good P (d.y c (K+1) z) (g.core c (K+1)))
    (hf : freePart P (g.rem (d.y c (K+1) z))) :
    (F A (d.m c z+K+1):ℝ) ≤ R*(P.U+1)^P.s := by
  have hd : d.m c z+K+1 ∣ d.y c (K+1) z := by
    rw [y,d.identity,add_assoc]
    exact dvd_mul_left _ _
  apply diagonal_cap (a:=g.a) _ hn g.seed.small
  have h1 : g.a ∣ g.tab.t.W := by
    have h2 := Nat.gcd_dvd_right (g.tab.r₀+(K+1)) g.tab.W₀
    rw [g.tab.init.signal] at h2
    exact h2.trans g.tab.t.prev_dvd
  refine ⟨by omega,(Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hg.nz) hd)).trans hg.size,
    (Nat.cast_le.mpr (Nat.primeFactorsList_sublist_of_dvd hd hg.nz).length_le).trans hg.budget,
    (Nat.cast_le.mpr (Nat.le_of_dvd g.tab.t.modpos h1)).trans (g.tab.modsize.trans g.tiny),
    _,d.diagonal z,?_⟩
  have h2 := g.big_part (d.residue c (K+1) z) (by omega) g.tab.room hf
  rw [g.ins_diag] at h2
  exact h2
end Draw
end
end E257.Grid
end

/- Sampled257 -/
section
namespace E257.Grid
open Finset Real CRT Box Sieve
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {K H R t₀ t : ℕ} {β : ℝ}

structure SampleSpace (g : Grid A P K H R t₀ t β) : Prop where
  high : 100 ≤ P.X
  modulus : 3*g.W*exp (98*log P.X/100) ≤ P.X
  shifts : 2 * exp (3*(H:ℝ)^14) ≤ √P.X
  room : Sieve.Room (log P.X) g.N (Sieve.depth (log P.X))
  level : 1 < log P.X

theorem sample_exists (g : Grid A P K H R t₀ t β) (h : SampleSpace g) (c : g.I) :
    Nonempty (Draw g c) := by
  obtain ⟨a,n,ha,hax,hlen,hmax⟩ := CRT.progression h.high g.modpos h.modulus (g.r c)
  have hx := h.high
  have hx0 : 0 ≤ P.X := by linarith
  have hs := h.shifts
  have hs' : exp (3*(H:ℝ)^14) ≤ √P.X := by linarith [sqrt_nonneg P.X]
  have hd (i : g.I) : (g.D i:ℝ) ≤ √P.X/2 := by
    have h1 := (Nat.cast_le.mpr (g.dle i)).trans g.tab.modsize
    have h2 := exp_le_exp.mpr (show (H:ℝ)^14 ≤ 3*(H:ℝ)^14 by
      linarith [show 0 ≤ (H:ℝ)^14 by positivity])
    linarith
  choose b hb hbi hbx using fun i : g.I => signed_shift hx hax
    ((hd i).trans (half_le_self (sqrt_nonneg P.X)))
    ((g.tab.shifts (g.idx i) 1 le_rfl ((Nat.le_add_left 1 K).trans g.tab.room)).trans hs')
    (g.shift i)
  let f (i : g.I) (j : ℕ) := b i+g.D i*j
  let m (i : g.I) (z : ℕ) := val (b i) g.W z / g.D i
  have hres (i : g.I) (j z : ℕ) : At (g.r c) g.W (val (f i j) g.W z) (g.h i j) := by
    have h1 : a + g.W*z ≡ g.r c [MOD g.W] := by
      simpa only [add_zero] using ha.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right g.W z))
    have h2 := (Int.natCast_modEq_iff.mpr h1).add (Int.ModEq.refl (g.h i j))
    unfold At
    refine Int.ModEq.trans ?_ h2
    apply congrArg (fun x : ℤ => x % (g.W:ℤ))
    unfold f Sieve.val
    push_cast
    rw [hbi,g.shift i j]
    unfold Grid.h
    ring
  have heq (i : g.I) (j z : ℕ) : val (f i j) g.W z = g.D i*(m i z+j) := by
    obtain ⟨_,_,q,hq,_⟩ := g.factors (hres i 1 z) le_rfl ((Nat.le_add_left 1 K).trans g.tab.room)
    have h1 : g.D i ∣ Nat.gcd (val (f i 1) g.W z) g.tab.t.W := by rw [g.core_eq (hres i 1 z),hq]; exact dvd_mul_right _ _
    have h2 := h1.trans (Nat.gcd_dvd_left _ _)
    have h3 (l : ℕ) : val (f i l) g.W z = val (b i) g.W z + g.D i*l := by
      unfold f Sieve.val; omega
    rw [h3] at h2
    have h4 := (Nat.dvd_add_left (dvd_mul_right _ _)).mp h2
    rw [h3,mul_add]
    unfold m
    rw [Nat.mul_div_cancel' h4]
  have hc := make_column h.level g.npos g.modpos h.room hlen f
  have hpos : 0 < P.X := by linarith
  have hroot : 2*√P.X ≤ P.X := by nlinarith [sq_sqrt hx0]
  have hsmall (i : g.I) (z) (hz : z ∈ sifted (log P.X) g.N n g.W f) :
      (val (b i) g.W z:ℝ) ≤ 2*P.X + √P.X := by
    have h1 := hmax z (mem_range.mp (hc.sub hz))
    unfold Sieve.val
    push_cast at h1 ⊢
    linarith [hbx i]
  have hall (i : g.I) (j : ℕ) : (f i j : ℤ) = a + g.h i j := by
    unfold f; push_cast; rw [hbi,g.shift i j]; unfold Grid.h; ring
  refine ⟨n,f,m,_,hc,hres,heq,?_,?_,?_⟩
  · intro i i' j he
    apply Int.ofNat_inj.mp
    rw [hall,hall,he]
  · intro i j _ hj z hz
    have h1 : val (f i j) g.W z = val (b i) g.W z + g.D i*j := by
      unfold f Sieve.val; omega
    rw [h1,Nat.cast_add,Nat.cast_mul,exp_log hpos]
    refine ⟨by unfold Sieve.val; have := hb i; omega,?_⟩
    have h2 := mul_le_mul (hd i) hj (Nat.cast_nonneg _) (by positivity)
    linarith [sq_sqrt hx0,hsmall i z hz]
  · intro i z hz
    exact (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (by linarith [hsmall i z hz])
end
end E257.Grid
end

/- ColumnGood257 -/
section
namespace E257.Grid
open Finset Real CRT Box Sieve
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {K H R t₀ t j z : ℕ} {β : ℝ}

def cutSize (N K : ℕ) := 200000*N*(K+1)^4
def limit (g : Grid A P K H R t₀ t β) := exp (log P.X / cutSize g.N K)
def cost (g : Grid A P K H R t₀ t β) :=
  badCost P.banned g.limit (√(3*P.X)) (exp (-3*log P.X/4))

structure Safe (g : Grid A P K H R t₀ t β) : Prop extends SampleSpace g where
  root : (K:ℝ)+1 ≤ √P.X
  length : K+1 ≤ Sieve.depth (log P.X)
  large : P.Z ≤ g.limit
  price : (g.N:ℝ)*(K+1)*g.cost ≤ 1/2
  budget : ((initialCost R K + factorCost P.s g.N t₀ t + 2*cutSize g.N K:ℕ):ℝ) ≤ P.U

variable {g : Grid A P K H R t₀ t β} {c : g.I}
namespace Draw
variable (d : Draw g c)

def active (g : Grid A P K H R t₀ t β) := (univ : Finset g.I) ×ˢ Icc 1 (K+1)
def goodSet := d.S.filter fun z =>
  ∀ p ∈ active g, clean P.banned (quotient (d.a p.1 p.2) g.W z)

theorem cut_eq (h : Safe g) :
    Z (log P.X) g.N (Sieve.depth (log P.X)) (K+1) = g.limit := by
  rw [Z,cut,divisor_low h.length,limit,cutSize]
  push_cast; rfl

theorem cut_pos (g : Grid A P K H R t₀ t β) : 0 < (cutSize g.N K:ℝ) := by
  have := g.npos
  unfold cutSize
  positivity

theorem is_rough (h : Safe g) (i : g.I) (hj : 1 ≤ j) (hj' : j ≤ K+1)
    (hz : z ∈ d.S) : rough g.limit (quotient (d.a i j) g.W z) := by
  rw [← cut_eq h]
  refine d.col.rough_at h.level g.npos g.modpos h.length ?_ i hj hj' hz
    (d.cop i hj (hj'.trans g.tab.room) z)
  intro p hp hle
  have h1 : g.N ≤ H := g.tab.card_le
  have h2 := g.tab.small p hp (hle.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) g.tab.room))
  exact (h2.trans g.tab.t.prev_dvd).trans (dvd_mul_right _ _)

theorem bound (h : Safe g) (i : g.I) (hj : 1 ≤ j) (hj' : j ≤ K+1) :
    Bounded d.S (log P.X) (d.a i j) g.W :=
  d.bounded _ _ hj ((by exact_mod_cast hj' : (j:ℝ) ≤ K+1).trans h.root)

theorem many_good (h : Safe g) : (d.S.card:ℝ)/2 ≤ d.goodSet.card := by
  have hx : 0 < P.X := by linarith [h.high]
  have hz : 1 ≤ g.limit := one_le_exp (div_nonneg (by linarith [h.level]) (cut_pos g).le)
  refine keep_half (T:=log P.X) d.col.classes (exp_pos _).le g.modpos hz (active g)
    (fun p => d.a p.1 p.2) ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_product.mp hp).2
    exact d.bound h _ h1 h2
  · intro p hp _ hx'
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_product.mp hp).2
    exact d.is_rough h _ h1 h2 hx'
  · rw [active,card_product,card_univ,Fintype.card_fin,Nat.card_Icc,Nat.add_sub_cancel,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one,exp_log hx]
    exact h.price

theorem good_event (h : Safe g) (hz : z ∈ d.goodSet) (i : g.I)
    (hj : 1 ≤ j) (hj' : j ≤ K+1) :
    Good P (d.y i j z) (g.core i j) ∧ freePart P (g.rem (d.y i j z)) := by
  obtain ⟨hz,hclean⟩ := mem_filter.mp hz
  have hclean' : clean P.banned (quotient (d.a i j) g.W z) :=
    hclean (i,j) (mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨hj,hj'⟩⟩)
  have hr := d.is_rough h i hj hj' hz
  rw [d.reduced] at hclean' hr
  have hf : freePart P (g.rem (d.y i j z)) :=
    ⟨hclean'.1,fun p hp hd => ⟨h.large.trans_lt (hr p hp hd),hclean'.2 p hp hd⟩⟩
  have hx : 0 < P.X := by linarith [h.high]
  have hs : 0 < d.y i j z ∧ (d.y i j z:ℝ) ≤ 3*P.X := by
    simpa only [exp_log hx] using! d.bound h i hj hj' z hz
  refine ⟨g.good (d.residue i j z) hj hj' hs.1 hs.2 ?_ hf,hf⟩
  have hy := g.gcd_rem (d.y i j z)
  have h0 : 0 < g.rem (d.y i j z) :=
    Nat.pos_of_ne_zero (right_ne_zero_of_mul (hy.symm.trans_ne hs.1.ne'))
  have hb := g.gcd_length (d.residue i j z) hj'
  have h1 : (g.rem (d.y i j z):ℝ) ≤ 3*P.X :=
    (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hs.2
  have h2 := (rough_length h0.ne' hr).trans (log_le_log (by positivity) h1)
  rw [log_mul (by norm_num) hx.ne',← mul_div_assoc,div_le_iff₀ (cut_pos g)] at h2
  have h3 : Ω (g.rem (d.y i j z)) ≤ 2*cutSize g.N K := by
    have hlog := log_le_log (by norm_num : (0:ℝ)<3) (by linarith [h.high] : 3 ≤ P.X)
    suffices h4 : ((g.rem (d.y i j z)).primeFactorsList.length:ℝ) ≤ 2*cutSize g.N K by
      unfold Ω; exact_mod_cast h4
    apply le_of_mul_le_mul_right _ (by linarith [h.level] : 0 < log P.X)
    linarith [mul_le_mul_of_nonneg_right hlog (cut_pos g).le]
  refine le_trans (Nat.cast_le.mpr ?_) h.budget
  have h4 := Ω_mul (Nat.gcd_pos_of_pos_right (d.y i j z) g.modpos) h0
  rw [← hy] at h4
  rw [h4]
  exact Nat.add_le_add hb h3
end Draw
end
end E257.Grid
end

/- PathBuild257 -/
section
namespace E257.Grid
open Finset Box
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {K H R t₀ t j l : ℕ} {β : ℝ}
variable {g : Grid A P K H R t₀ t β} {c : g.I}

theorem Draw.cop_path (d : Draw g c) (i : g.I) (hj : 1 ≤ j) (hj' : j ≤ H) (z : ℕ) :
    (d.m i z+j).Coprime (g.D i) := by
  obtain ⟨_,h1,q,hq,hco,_⟩ := g.factors (d.residue i j z) hj hj'
  have he := g.gcd_rem (d.y i j z)
  rw [show Nat.gcd (d.y i j z) g.W = _ from h1,hq, mul_assoc, mul_assoc] at he
  have h2 := d.identity i j z
  rw [show d.m i z+j = q*(g.inserted c i j * g.rem (d.y i j z)) from
    Nat.eq_of_mul_eq_mul_left (g.dpos i) (h2.symm.trans he)]
  apply hco.mul_left
  apply Nat.Coprime.mul_left
  · exact (g.cop.symm.of_dvd_right (g.dvd i)).of_dvd_left (g.ins_dvd c i j)
  · exact (g.rem_cop (d.residue i j z) hj hj').of_dvd_right
      ((g.dvd i).trans (dvd_mul_right _ _))

theorem paths (h : Safe g) (hs : 0 < P.s) (d : ∀ c : g.I, Draw g c) (z : g.I → ℕ)
    (hz : ∀ c, z c ∈ (d c).goodSet) :
    ∃ p : Paths P K g.N g.rankCount, ∀ i c, p.start i c = (d c).m i (z c) := by
  obtain ⟨code, hc⟩ := g.encoder hs
  refine ⟨⟨fun i c => (d c).m i (z c),
    fun i c j l => speed (g.lab i) l * ((d c).m i (z c)+(j+1)), g.lab,
    fun i j => g.core i (j+1), code, g.labels, ?_,?_,?_,?_,?_⟩,fun _ _ => rfl⟩
  · intro i c j _
    simp [speed,add_assoc]
  · intro i c j _ l hl
    exact (Nat.mul_pos (g.prefix_pos i hl) (by omega)).ne'
  · intro i c j hj l hl
    constructor
    · simp only [speed]
      rw [prod_range_succ]; ring
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.prod_left
      intro k hk
      have hk := mem_range.mp hk
      exact (g.labels i).disj k (hk.trans hl) l hl hk.ne
    · exact ((d c).cop_path (j:=j+1) i (by omega) (by have := g.tab.room; omega) (z c)).of_dvd_right
        (lab_dvd hl (g.lab i))
  · intro i c j hj
    change Good P (g.D i * _) _
    rw [← (d c).identity]
    exact ((d c).good_event h (hz c) i (by omega) (by omega)).1
  · intro j hj l hl i i' hcc
    obtain ⟨hh,hlab⟩ := hc j hj l hl i i' hcc
    refine ⟨fun c => g.same_prefix i i' hl hlab ?_,fun u hu => hlab u hu.ne⟩
    rw [← (d c).identity,← (d c).identity,(d c).coherent i i' _ hh]
end
end E257.Grid
end

/- MeanRow257 -/
section
namespace E257.Grid
open Finset Real Box Sieve
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {K H R t₀ t j n : ℕ} {β : ℝ}
variable {g : Grid A P K H R t₀ t β} {c : g.I}

structure Delay (g : Grid A P K H R t₀ t β) : Prop where
  late : K+1 + 16*factorCost P.s g.N t₀ t ≤ H
  deep : 2*(K+1) ≤ depth (log P.X)

def charge (R j n : ℕ) := (3*((R:ℝ)+2)*j)^2 * exp ((n:ℝ)/16)

theorem charge_le (hj : j = K+1+n) :
    (CRT.linear R (K+1) j:ℝ)^2 * exp ((n:ℝ)/16) ≤ charge R j n := by
  have h : (K:ℝ)+1+j+1 ≤ 3*j := by exact_mod_cast (by omega : K+1+j+1 ≤ 3*j)
  unfold charge CRT.linear
  push_cast
  rw [mul_comm 3 ((R:ℝ)+2), mul_assoc _ 3]
  gcongr

theorem charge_one (R n : ℕ) (hj : 1 ≤ j) : 1 ≤ charge R j n := by
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by nlinarith))
    (one_le_exp (by positivity))

namespace Draw
variable (d : Draw g c)
theorem gcd_charge (h : Delay g) (i : g.I) (hj : j = K+1+n) (hl : H < j) :
    tau (Nat.gcd (d.a i j) g.W) ≤ charge R j n := by
  rw [← d.gcd_y i j 0]
  apply (g.gcd_tau (d.residue i j 0)).trans
  apply le_trans _ (charge_le hj)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← exp_log (by positivity : (0:ℝ)<2^factorCost P.s g.N t₀ t),log_pow]
  apply exp_le_exp.mpr
  have h1 : (16:ℝ)*factorCost P.s g.N t₀ t ≤ n := by
    exact_mod_cast (by have := h.late; omega : 16*factorCost P.s g.N t₀ t ≤ n)
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    Nat.cast_nonneg (α:=ℝ) (factorCost P.s g.N t₀ t)]

theorem point (h : Delay g) (i : g.I) (hj : j = K+1+n)
    (ho : i ≠ c ∨ j ≠ K+1) (z : ℕ) :
    (F A (d.m i z+j):ℝ) ≤ charge R j n * tau (quotient (d.a i j) g.W z) := by
  refine (F_bound A _).2.trans ?_
  by_cases hl : j ≤ H
  · rw [d.signal (by omega) hl,g.ins_off c i ho,one_mul]
    apply (tau_mul _ _).trans
    apply mul_le_mul_of_nonneg_right _ (by unfold tau; positivity)
    refine (tau_le_self _).trans ((Nat.cast_le.mpr (g.tab.init.growth j)).trans ?_)
    rw [Nat.cast_pow]
    exact (le_mul_of_one_le_right (by positivity)
      (one_le_exp (by positivity))).trans (charge_le hj)
  · have hy : d.m i z+j ∣ d.y i j z := by rw [y,d.identity]; exact dvd_mul_left _ _
    have hp : d.y i j z ≠ 0 := by rw [y,d.identity]; exact (Nat.mul_pos (g.dpos i) (by omega)).ne'
    have ht : tau (d.m i z+j) ≤ tau (d.y i j z) := by
      apply Nat.cast_le.mpr
      apply card_le_card
      exact fun a ha => Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp ha).1.trans hy,hp⟩
    refine ht.trans ?_
    rw [y,val_factor]
    exact (tau_mul _ _).trans (mul_le_mul_of_nonneg_right (d.gcd_charge h i hj (by omega))
      (by unfold tau; positivity))
end Draw
end
end E257.Grid
end

/- MeanAll257 -/
section
namespace E257.Grid
open Finset Real Sieve
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {K H R t₀ t j n N : ℕ} {β : ℝ}
variable {g : Grid A P K H R t₀ t β} {c : g.I}

theorem mb_lo (hn : 0 < N) (hj : 1 ≤ j) : 132*(j:ℝ)^2 ≤ meanBound N j := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hJ : (1:ℝ) ≤ j := by exact_mod_cast hj
  apply mul_le_mul _ (pow_le_pow_right₀ hJ (by decide : 2 ≤ 10)) (by positivity) (by positivity)
  linarith [one_le_pow₀ (n:=4) hN]

theorem deep_aux (h : Delay g) (hx : 1 < log P.X)
    (hj : j = K+1+n) (hd : depth (log P.X) < j) :
    log P.X ^ 2 ≤ exp ((n:ℝ)/16) := by
  have he : (j:ℝ) ≤ 2*n := by exact_mod_cast (by have := h.deep; omega : j ≤ 2*n)
  have hh : 100*log (log P.X) ≤ (j:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hd.le)
  rw [← exp_log (by positivity : 0 < log P.X ^ 2),log_pow]
  norm_num
  linarith [Nat.cast_nonneg (α:=ℝ) n]

namespace Draw
variable (d : Draw g c)

theorem quot_mean (h : Delay g) (hx : Safe g) (i : g.I) (hj : j = K+1+n)
    (hs : (j:ℝ) ≤ √P.X) :
    ∑ z ∈ d.S, tau (quotient (d.a i j) g.W z) ≤
    meanBound g.N j * charge R j n ^ 2 * exp ((n:ℝ)/16) * d.S.card := by
  have hjp : 1 ≤ j := by omega
  have h1 := one_le_pow₀ (n:=2) (charge_one R n hjp)
  have h2 := one_le_exp (by positivity : 0 ≤ (n:ℝ)/16)
  have h3 : 0 ≤ meanBound g.N j := by unfold meanBound; positivity
  have hb := d.bounded i j hjp hs
  by_cases hd : j ≤ depth (log P.X)
  · apply le_trans (b:=meanBound g.N j * charge R j n ^ 2 * d.S.card) _ <|
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h2) (by positivity)
    by_cases hl : j ≤ H
    · exact (d.col.exact_short i j hjp hd hb (fun z _ => d.cop i hjp hl z)).trans <|
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h3 h1) (by positivity)
    · exact (d.col.short i j hjp hd hb).trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold tau; positivity)
          (d.gcd_charge h i hj (by omega)) 2) h3) (by positivity)
  · have hm : 132 ≤ meanBound g.N j := by
      refine le_trans ?_ (mb_lo g.npos hjp)
      have h4 : (1:ℝ) ≤ j := by exact_mod_cast hjp
      linarith [one_le_pow₀ (n:=2) h4]
    exact (d.col.mean i j hb).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (hm.trans (le_mul_of_one_le_right h3 h1))
        (deep_aux h hx.level hj (by omega)) (by positivity) (by positivity)) (by positivity))

def price (R N K : ℕ) := 40000000000000*(3*((R:ℝ)+2))^6*N^4*((K:ℝ)+2)^16
def coeff (n : ℕ) := ((n:ℝ)+1)^16 * exp ((n:ℝ)/4)

theorem combine (R N : ℕ) (hj : j = K+1+n) :
    charge R j n * (meanBound N j * charge R j n ^ 2 * exp ((n:ℝ)/16)) ≤
      price R N K * coeff n := by
  have h1 : (j:ℝ) ≤ ((K:ℝ)+2)*(n+1) := by
    rw [hj]; push_cast; nlinarith [show 0 ≤ (K:ℝ)*n by positivity]
  have he : exp ((n:ℝ)/4) = exp ((n:ℝ)/16)^4 := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  unfold price coeff charge meanBound
  rw [he]
  have hr : 0 ≤ (R:ℝ)+2 := by positivity
  generalize ((R:ℝ)+2) = q at *
  generalize ((K:ℝ)+2) = a at *
  generalize ((n:ℝ)+1) = b at *
  calc
    _ = 40000000000000*(3*q)^6*N^4*(j:ℝ)^16*exp ((n:ℝ)/16)^4 := by ring
    _ ≤ 40000000000000*(3*q)^6*N^4*(a*b)^16*exp ((n:ℝ)/16)^4 := by gcongr
    _ = _ := by ring

theorem all_mean (h : Delay g) (hx : Safe g) (i : g.I) (hj : j = K+1+n)
    (ho : i ≠ c ∨ j ≠ K+1) :
    ∑ z ∈ d.S, (F A (d.m i z+j):ℝ) ≤ price R g.N K * coeff n * d.S.card := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (combine R g.N hj) (by positivity))
  have hjp : 1 ≤ j := by omega
  have hc := charge_one R n hjp
  by_cases hs : (j:ℝ) ≤ √P.X
  · rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (d.quot_mean h hx i hj hs) (by linarith))
    rw [mul_sum]
    exact sum_le_sum fun z _ => d.point h i hj ho z
  · rw [mul_comm _ (d.S.card:ℝ),← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun z hz => ((F_bound A _).2.trans (tau_le_self _)).trans ?_
    have hJ : (1:ℝ) ≤ j := by exact_mod_cast hjp
    have hX : P.X ≤ (j:ℝ)^2 := (sqrt_le_iff.mp (le_of_not_ge hs)).2
    have hm := mb_lo g.npos hjp
    have h0 : 0 ≤ meanBound g.N j := by unfold meanBound; positivity
    rw [Nat.cast_add]
    refine le_trans (b:=meanBound g.N j) ?_ (le_mul_of_one_le_left (by positivity) hc |>.trans' ?_)
    · nlinarith [d.small i z hz]
    · exact (le_mul_of_one_le_right h0 (one_le_pow₀ (n:=2) hc)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))
end Draw
end
end E257.Grid
end

/- TailColumn257 -/
section
namespace E257.Grid.Draw
open Finset Real Sieve
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {b K H R t₀ t : ℕ} {β : ℝ}
variable {g : Grid A P K H R t₀ t β} {c : g.I}
def tailWeight (b n : ℕ) := coeff (n+1) * (1/(b:ℝ))^(n+1)
def mass (b : ℕ) := ∑' n : ℕ, tailWeight b n

set_option maxHeartbeats 1500000 in
theorem summable_tailWeight (hb : 2 ≤ b) : Summable (tailWeight b) := by
  let r := exp (1/4) * (1/(b:ℝ))
  have h1 : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hr : 0 < r := by unfold r; positivity
  have hh : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr.le]
    unfold r
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity),one_mul]
    exact (exp_lt_exp.mpr (by norm_num : (1:ℝ)/4 < 1/2)).trans_le (exp_half_le_two.trans h1)
  have ht := (summable_nat_add_iff 2).mpr (summable_pow_mul_geometric_of_norm_lt_one 16 hh)
  refine (ht.mul_right r⁻¹).congr ?_
  intro n
  change ((↑(n+2:ℕ):ℝ)^16*r^(n+2))*r⁻¹ = _
  rw [mul_assoc,pow_succ r (n+1),mul_assoc,mul_inv_cancel₀ hr.ne',mul_one]
  unfold tailWeight coeff r
  rw [mul_pow,← exp_nat_mul,← mul_assoc,show (↑(n+1:ℕ):ℝ)*(1/4) = (↑(n+1:ℕ):ℝ)/4 by ring]
  rw [show (↑(n+2:ℕ):ℝ) = (↑(n+1:ℕ):ℝ)+1 by push_cast; ring]

theorem mass_pos (b : ℕ) : 0 ≤ mass b :=
  tsum_nonneg fun _ => by unfold tailWeight coeff; positivity

variable (d : Draw g c)
theorem tail_mean (h : Delay g) (hx : Safe g) (hb : 2 ≤ b) (i : g.I) :
    ∑ z ∈ d.S, T A b (d.m i z+K+1) ≤ price R g.N K * mass b * d.S.card := by
  have h₁ := hasSum_sum (f:=fun z n =>
      (F A (d.m i z+K+1+n+1):ℝ) * (1/(b:ℝ))^(n+1))
    (a:=fun z => T A b (d.m i z+K+1)) (s:=d.S) (fun _ _ => tail_series A hb _)
  have h₂ := (((summable_tailWeight hb).hasSum).mul_left (price R g.N K)).mul_right (d.S.card:ℝ)
  unfold mass
  rw [← h₁.tsum_eq,← h₂.tsum_eq]
  refine h₁.summable.tsum_le_tsum (fun n => ?_) h₂.summable
  have he (z : ℕ) : d.m i z+K+1+n+1 = d.m i z+(K+1+(n+1)) := by omega
  simp only [he,← sum_mul,tailWeight]
  refine le_trans (mul_le_mul_of_nonneg_right (d.all_mean h hx i (n:=n+1) rfl
    (Or.inr (by omega))) (by positivity : 0 ≤ (1/(b:ℝ))^(n+1))) ?_
  exact le_of_eq (by ac_rfl)

theorem off_mean (h : Delay g) (hx : Safe g) (i : g.I) (hi : i ≠ c) :
    ∑ z ∈ d.S, (F A (d.m i z+K+1):ℝ) ≤ price R g.N K * d.S.card := by
  have hh := d.all_mean h hx i (n:=0) rfl (Or.inl hi)
  simpa [add_assoc,coeff] using hh

theorem total (h : Delay g) (hx : Safe g) (hb : 2 ≤ b)
    (hp : 2*g.N*price R g.N K*(1+mass b) < √(t:ℝ)) :
    (∑ z ∈ d.S, ((∑ i ∈ univ.erase c, (F A (d.m i z + K + 1) : ℝ)) +
    ∑ i, T A b (d.m i z + K + 1))) < (d.goodSet.card:ℝ) * √(t:ℝ) := by
  rw [sum_add_distrib,sum_comm,sum_comm (s:=d.S)]
  have h1 : (∑ i ∈ univ.erase c, ∑ z ∈ d.S, (F A (d.m i z + K + 1) : ℝ)) ≤
      (g.N:ℝ)*(price R g.N K*d.S.card) := by
    apply le_trans (sum_le_sum (fun i hi => d.off_mean h hx i (mem_erase.mp hi).1))
    rw [sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by unfold price; positivity)
    exact (card_le_card (erase_subset _ _)).trans (by simp)
  have h2 := sum_le_sum (s:=univ) (fun i _ => d.tail_mean h hx hb i)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h2
  have h3 : (0:ℝ) < d.S.card := by exact_mod_cast card_pos.mpr d.col.classes.nonempty
  refine (add_le_add h1 h2).trans_lt (lt_of_lt_of_le ?_
    (mul_le_mul_of_nonneg_right (d.many_good hx) (sqrt_nonneg _)))
  convert mul_lt_mul_of_pos_left hp (half_pos h3) using 1
  ring
end
end E257.Grid.Draw
end

/- Sieve257 -/
section
open Finset
namespace E257
noncomputable section

/-- Lines 99–101. Here 2*l is the even truncation order. -/
def upper (t l : ℕ) : ℤ := ∑ i ∈ range (2*l+1), (-1:ℤ)^i * t.choose i
theorem band_zero (l : ℕ) : upper 0 l = 1 := by
  unfold upper
  rw [sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
  · simp

theorem band_pos (t l : ℕ) : upper (t+1) l = t.choose (2*l) := by
  unfold upper
  rw [Int.alternating_sum_range_choose_eq_choose, pow_mul]
  norm_num

theorem band_nonneg (t l : ℕ) : 0 ≤ upper t l := by
  cases t with
  | zero => simp [band_zero]
  | succ t => rw [band_pos]; positivity

theorem brackets (I : Finset ℕ) (T L : ℕ → ℕ) :
    let U := fun k => upper (T k) (L k)
    let B := fun k => ((T k).choose (2*L k) : ℤ)
    let E := if ∀ i ∈ I, T i = 0 then (1:ℤ) else 0
    (∏ i ∈ I, U i) - (∑ k ∈ I, B k * ∏ i ∈ I.erase k, U i) ≤ E ∧
    E ≤ ∏ i ∈ I, U i := by
  intro U B E
  have hU (i) : 0 ≤ U i := band_nonneg _ _
  have hB (i) : 0 ≤ B i := by unfold B; positivity
  have h0 (i) (_ : i ∈ I) : 0 ≤ B i * ∏ j ∈ I.erase i, U j :=
    mul_nonneg (hB i) (prod_nonneg fun j _ => hU j)
  by_cases h : ∀ i ∈ I, T i = 0
  · have hp : ∏ i ∈ I, U i = 1 := prod_eq_one fun i hi => by simp [U,h i hi,band_zero]
    rw [show E = 1 from if_pos h,hp]
    exact ⟨sub_le_self _ (sum_nonneg h0),le_rfl⟩
  · rw [show E = 0 from if_neg h]
    push Not at h
    obtain ⟨i,hi,ht⟩ := h
    have he : U i ≤ B i := by
      dsimp [U,B]
      cases e : T i with
      | zero => contradiction
      | succ n => rw [band_pos]; exact_mod_cast Nat.choose_le_succ n _
    refine ⟨sub_nonpos.mpr ?_,prod_nonneg fun j _ => hU j⟩
    apply le_trans _ (single_le_sum h0 hi)
    rw [← mul_prod_erase _ _ hi]
    exact mul_le_mul_of_nonneg_right he (prod_nonneg fun j _ => hU j)

/-- Finite selection without independence. The cost is summed over all outcomes. -/
theorem select_good (G S : Finset ℕ) (sub : G ⊆ S) (f : ℕ → ℝ)
    (hn : ∀ i ∈ S, 0 ≤ f i) (x : ℝ) (h : ∑ i ∈ S, f i < G.card * x) :
    ∃ i ∈ G, f i ≤ x := by
  by_contra! hx
  have h1 : ∑ _i ∈ G, x ≤ ∑ i ∈ G, f i := sum_le_sum fun i hi => (hx i hi).le
  rw [sum_const,nsmul_eq_mul] at h1
  exact (not_lt.mpr (h1.trans (sum_le_sum_of_subset_of_nonneg sub
    (fun i hi _ => hn i hi)))) h

/-- The progression for one column can be chosen independently of every other
    column. Here I is the index of a column, z is the trial number. -/
structure Trials (A : Set ℕ) (b D : ℕ) (P : Scale) (K : ℕ) where
  N : ℕ
  r : ℕ
  start : Fin N → Fin N → ℕ → ℕ
  G : Fin N → Finset ℕ
  S : Fin N → Finset ℕ
  sub : ∀ j, G j ⊆ S j
  paths : ∀ z : Fin N → ℕ, (∀ j, z j ∈ G j) →
    ∃ p : Paths P K N r, ∀ i j, p.start i j = start i j (z j)
  budget : 1 + K * P.s * r ≤ N
  t : ℝ
  lo : 1 < t
  high : ℝ
  diag : ∀ j, ∀ z ∈ G j, t ≤ (F A (start j j z + K + 1) : ℝ)
  cap : ∀ j, ∀ z ∈ G j, (F A (start j j z + K + 1) : ℝ) ≤ high
  mean : ∀ j, (∑ z ∈ S j, ((∑ i ∈ univ.erase j, (F A (start i j z + K + 1) : ℝ)) +
    ∑ i, T A b (start i j z + K + 1))) < (G j).card * Real.sqrt t
  bound : ℝ
  pos : 0 ≤ bound
  scaled : (D:ℝ) * (high + Real.sqrt t) ≤ b * bound
  size : bound ^ N < (b:ℝ) ^ (K * (N - (1 + K * P.s * r)))

theorem trials_signals {A : Set ℕ} {b D K : ℕ} {P : Scale} (hb : 2 ≤ b)
    (x : Trials A b D P K) : Nonempty (Signals A b D P K) := by
  let f := fun j z => (∑ i ∈ univ.erase j, (F A (x.start i j z + K + 1) : ℝ)) +
    ∑ i, T A b (x.start i j z + K + 1)
  have hp (j z) (_ : z ∈ x.S j) : 0 ≤ f j z := by
    refine add_nonneg (sum_nonneg ?_) (sum_nonneg fun i _ => T_pos A hb _)
    intro i _
    apply Int.cast_nonneg
    apply sum_nonneg
    intro d _
    unfold wt
    split <;> norm_num
  choose z hz he using fun j => select_good _ _ (x.sub j) (f j) (hp j) _ (x.mean j)
  obtain ⟨p,hp⟩ := x.paths z hz
  refine ⟨⟨x.N,x.r,p,x.budget,x.t,x.lo,x.high,?_,?_,?_,x.bound,x.pos,x.scaled,x.size⟩⟩
  · intro j; rw [hp]; exact x.diag j _ (hz j)
  · intro j; rw [hp]; exact x.cap j _ (hz j)
  · intro j; unfold error; simp_rw [hp]; exact he j
end
end E257
end

/- TrialsBuild257 -/
section
namespace E257.Grid
open Finset Real Sieve
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {b K H R t₀ t δ : ℕ} {β : ℝ}
variable {g : Grid A P K H R t₀ t β}

theorem size_bound (hb : 2 ≤ b) (hs : 0 < P.s) (g : Grid A P K H R t₀ t β) :
    exp ((K:ℝ)/8) ^ g.N < (b:ℝ) ^ (K * (g.N - (1+K*P.s*g.rankCount))) := by
  have h1 : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h2 := exp_half_le_two.trans h1
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (exp_pos _).le h2 _)
  rw [← exp_nat_mul,← exp_nat_mul,exp_lt_exp]
  have he : (g.N:ℝ) ≤ 2*(↑(g.N - (1+K*P.s*g.rankCount)):ℝ) := by
    exact_mod_cast (by have := g.rank_budget hs; omega :
      g.N ≤ 2*(g.N - (1+K*P.s*g.rankCount)))
  rw [Nat.cast_mul]
  have hk : (0:ℝ) < K := by exact_mod_cast (by have := g.tab.big; omega : 0 < K)
  have hn : (0:ℝ) < g.N := by exact_mod_cast g.npos
  linarith [mul_le_mul_of_nonneg_left he hk.le,mul_pos hk hn]

theorem trials (hb : 2 ≤ b) (hs : 0 < P.s) (ht : 1 < t)
    (h : Delay g) (hx : Safe g) (hn : ¬Witness A P)
    (hp : 2*g.N*Draw.price R g.N K*(1+Draw.mass b) < √(t:ℝ))
    (hc : (δ:ℝ)*(R*(P.U+1)^P.s+√(t:ℝ)) ≤ exp ((K:ℝ)/8)) :
    Nonempty (Trials A b δ P K) := by
  let d (c : g.I) := Classical.choice (sample_exists g hx.toSampleSpace c)
  refine ⟨⟨g.N,g.rankCount,fun i c => (d c).m i,fun c => (d c).goodSet,
    fun c => (d c).S,fun _ => filter_subset _ _,paths hx hs d,by have := g.rank_budget hs; omega,
    t,by exact_mod_cast ht,R*(P.U+1)^P.s,fun c z _ => (d c).diag_lower z,?_,
    fun c => (d c).total h hx hb hp,exp ((K:ℝ)/8),(exp_pos _).le,?_,size_bound hb hs g⟩⟩
  · intro c z hz
    obtain ⟨hg,hf⟩ := (d c).good_event hx hz c (j:=K+1) (by omega) le_rfl
    exact (d c).diag_upper hn z hg hf
  · exact hc.trans (le_mul_of_one_le_left (exp_pos _).le
      (by exact_mod_cast (by omega : 1 ≤ b)))
end
end E257.Grid
end

/- Quantifiers257 -/
section
open Real Filter Finset
namespace E257
noncomputable section
open scoped Classical

def scale (γ β : ℝ) (k : ℕ) (X : ℝ) (B : Finset ℕ) : Scale :=
  ⟨⌊γ*√(log k)⌋₊, X, exp ((k:ℝ)^β), X ^ (1 / exp ((k:ℝ)^β)), B⟩

def OnScales (γ β : ℝ) (f : ℕ → Scale → Prop) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ X : ℝ, exp (exp k) ≤ X → ∀ B : Finset ℕ,
    (∀ p ∈ B, Nat.Prime p) → (B.card:ℝ) ≤ (scale γ β k X B).Z →
    f k (scale γ β k X B)

variable (A : Set ℕ) (b : ℕ)

/-- The missing construction. This is a definition, not a proved lemma.
    The integer sequence premise permits use of the positive tail gap.
    The final argument is failure of a witness on this one scale. -/
def Construction : Prop :=
  ∀ D : ℕ, 0 < D → (∃ u : ℕ → ℤ, ∀ m, (u m : ℝ) = D * T A b m) →
    ∀ γ β : ℝ, 0 < γ → log 2 * γ^2 < β → β < 1 →
    OnScales γ β (fun k P => ¬ Witness A P → Nonempty (Trials A b D P k))

def Growing : Prop :=
  ∀ γ β : ℝ, 0 < γ → log 2 * γ^2 < β → β < 1 →
    OnScales γ β (fun _ P => Witness A P)

variable {A b}
/-- Theorem 1 with the construction hypothesis explicit. -/
theorem growing_layers (hb : 2 ≤ b) (hc : Construction A b) (hr : ¬ Irrational (S A b)) :
    Growing A := by
  obtain ⟨D,hD,u,hu,hs⟩ := integer_tails A hb hr
  have hp : 0 < D.toNat := by omega
  have hu' (m) : (u m : ℝ) = D.toNat * T A b m := by
    rw [hu,← Int.cast_natCast,Int.toNat_of_nonneg hD.le]
  intro γ β hg hβ h1
  apply (hc _ hp ⟨u,hu'⟩ γ β hg hβ h1).mono
  intro k h X hX B hB hsize
  by_contra hn
  obtain ⟨w⟩ := h X hX B hB hsize hn
  obtain ⟨x⟩ := trials_signals hb w
  obtain ⟨v⟩ := to_sample A hb x
  apply hn (reject A hp hb u hu' _ v)
  intro m
  rw [hs,Int.toNat_of_nonneg hD.le]

theorem parameters {c : ℝ} (hc : 0 < c) (h : c < 1 / √(log 2)) :
    ∃ γ β : ℝ, c < γ ∧ log 2 * γ^2 < β ∧ β < 1 := by
  obtain ⟨γ,hγ,h1⟩ := exists_between h
  have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
  have h3 := (lt_div_iff₀ (sqrt_pos_of_pos h2)).mp h1
  have h4 : 0 < γ := hc.trans hγ
  have h5 : (γ * √(log 2))^2 < 1 := by
    nlinarith [show 0 < γ * √(log 2) by positivity]
  rw [mul_pow,sq_sqrt h2.le,mul_comm] at h5
  obtain ⟨β,hβ,h6⟩ := exists_between h5
  exact ⟨γ,β,hγ,hβ,h6⟩

theorem sublinear {β δ : ℝ} (hβ : β < 1) (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ)^β < δ * k := by
  have hh := (tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).eventually (gt_mem_nhds hd)
  apply (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (p:=fun x => x^β < δ*x)
  filter_upwards [hh,eventually_gt_atTop (0:ℝ)] with x hx hx0
  change x ^ (-(1-β)) < δ at hx
  rw [neg_sub,rpow_sub hx0,rpow_one] at hx
  exact (div_lt_iff₀ hx0).mp hx

theorem root_margin {c γ : ℝ} (hc : 0 < c) (h : c < γ) :
    ∀ᶠ k : ℕ in atTop, c * √(log k + 1) ≤ γ * √(log k) := by
  have hd : 0 < γ^2-c^2 := by nlinarith
  apply (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (p:=fun x => c * √(x+1) ≤ γ * √x)
  filter_upwards [eventually_gt_atTop (c^2/(γ^2-c^2)), eventually_gt_atTop (0:ℝ)] with x hx hp
  have hm := (div_lt_iff₀ hd).mp hx
  have hh : (c * √(x+1))^2 ≤ (γ * √x)^2 := by
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt hp.le]
    linarith
  have hγ := hc.trans h
  nlinarith [show 0 ≤ γ * √x by positivity]

theorem above_Z {P : Scale} {d c e : ℕ} (hd : P.s < d.primeFactors.card)
    (he : d = c*e) (he' : 1 < e) (hf : freePart P e) : P.Z < d := by
  have hd0 : d ≠ 0 := by
    intro h
    simp [h] at hd
  obtain ⟨p,hp,hpe⟩ := Nat.exists_prime_and_dvd he'.ne'
  have hpd : p ∣ d := he ▸ hpe.trans (dvd_mul_left _ _)
  exact (hf.2 p hp hpe).1.trans_le (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hpd)

/-- A direct uniform window, using X = exp(exp Y). -/
theorem window {x Y z : ℝ} (hY : 3 ≤ Y) (hz : z ≤ Y/2)
    (hlo : exp (exp Y) ^ (1/exp z) < x) (hhi : x ≤ 3 * exp (exp Y)) :
    Y/2 < x ∧ Y/2 < log (log x) ∧ log (log x) ≤ 2*Y := by
  rw [rpow_def_of_pos (exp_pos _), log_exp, ← div_eq_mul_one_div, ← exp_sub] at hlo
  have h1 : exp (exp (Y/2)) < x :=
    lt_of_le_of_lt (exp_le_exp.mpr (exp_le_exp.mpr (by linarith))) hlo
  have h2 := log_lt_log (exp_pos _) h1
  rw [log_exp] at h2
  have h3 := log_lt_log (exp_pos _) h2
  rw [log_exp] at h3
  have h4 : exp Y + 3 ≤ exp (2*Y) := by
    rw [two_mul,exp_add]
    nlinarith [add_one_le_exp Y]
  have h5 : 3 * exp (exp Y) ≤ exp (exp (2*Y)) := by
    apply le_trans _ (exp_le_exp.mpr h4)
    rw [exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 3]) (exp_pos _).le
  have hx := (exp_pos _).trans h1
  have h6 := log_le_log hx (hhi.trans h5)
  rw [log_exp] at h6
  have h7 := log_le_log ((exp_pos _).trans h2) h6
  rw [log_exp] at h7
  exact ⟨by linarith [add_one_le_exp (Y/2),add_one_le_exp (exp (Y/2))],h3,h7⟩
end
end E257
end

/- Corollaries257 -/
section
open Filter Finset Real
namespace E257
noncomputable section
variable {A : Set ℕ} {b : ℕ} {γ β c ξ : ℝ}
def ll (d : ℕ) := log (log d)
def Low (A : Set ℕ) (c : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, d ∈ A → (d.primeFactors.card:ℝ) ≤ c * √(log (ll d))
def Mixed (A : Set ℕ) (c ξ : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, d ∈ A → (d.primeFactors.card:ℝ) ≤ c * √(log (log (ll d))) ∨
    (ll d)^ξ ≤ (d.primeFactorsList.length:ℝ)

/-- Use the empty forbidden set. This is the common input to both corollaries. -/
theorem window_witness (hg : Growing A) (hc : 0 < c) (hγ : c < γ)
    (hβ : log 2 * γ^2 < β) (hb : β < 1) (n : ℕ) :
    ∀ᶠ k : ℕ in atTop, (3:ℝ) ≤ k ∧ ∀ Y : ℝ, (k:ℝ) ≤ Y →
      ∃ d ∈ A, n ≤ d ∧ Y/2 < ll d ∧ ll d ≤ 2*Y ∧
      c * √(log k+1) < (d.primeFactors.card:ℝ) ∧
      (d.primeFactorsList.length:ℝ) ≤ exp ((k:ℝ)^β) := by
  have hγ0 := hc.trans hγ
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (3+2*(n:ℝ)))
  filter_upwards [ht, hg γ β hγ0 hβ hb, root_margin hc hγ,
    sublinear hb (show (0:ℝ) < 1/2 by norm_num)] with k hk h hm hs
  have hk' : (3:ℝ) ≤ k := by linarith [show (0:ℝ) ≤ n by positivity]
  refine ⟨hk',?_⟩
  intro Y hy
  obtain ⟨d,hd,hhi,hω,_,hΩ,a,e,he,_,he',hf⟩ :=
    h (exp (exp Y)) (exp_le_exp.mpr (exp_le_exp.mpr hy)) ∅ (by simp)
      (by simp only [card_empty,Nat.cast_zero,scale]; positivity)
  have hh := above_Z hω he he' hf
  obtain ⟨hx,hlo,hup⟩ := window (hk'.trans hy) (show (k:ℝ)^β ≤ Y/2 by linarith) hh hhi
  have hl : 0 ≤ log k := log_nonneg (by linarith)
  refine ⟨d,hd,?_,hlo,hup,hm.trans_lt ?_,hΩ⟩
  · exact_mod_cast (show (n:ℝ) ≤ d by linarith)
  · exact (Nat.floor_lt (by positivity : 0 ≤ γ * √(log k))).mp hω

theorem log_twice {x : ℝ} (hx : 0 < x) : log (2*x) ≤ log x + 1 := by
  rw [log_mul (by norm_num) hx.ne']
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem low_excludes (hc : 0 < c) (h : c < 1 / √(log 2)) (H : Low A c) :
    ¬ Growing A := by
  intro g
  obtain ⟨γ,β,hγ,hβ,h1⟩ := parameters hc h
  obtain ⟨n,hn⟩ := eventually_atTop.1 H
  obtain ⟨k,hk,he⟩ := (window_witness g hc hγ hβ h1 n).exists
  obtain ⟨d,hd,hdn,hlo,hup,hf,_⟩ := he k le_rfl
  have hu := (log_le_log (by linarith : 0 < ll d) hup).trans (log_twice (by linarith))
  exact (not_lt.mpr ((hn d hdn hd).trans (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt hu) hc.le))) hf

theorem mixed_excludes (hc : 0 < c) (h : c < 1 / √(log 2)) (hx : 0 < ξ)
    (H : Mixed A c ξ) : ¬ Growing A := by
  intro g
  obtain ⟨γ,β,hγ,hβ,h1⟩ := parameters hc h
  obtain ⟨n,hn⟩ := eventually_atTop.1 H
  obtain ⟨k,⟨hk,he⟩,hs⟩ := ((window_witness g hc hγ hβ h1 n).and
    (sublinear h1 (show 0 < ξ/2 by positivity))).exists
  obtain ⟨d,hd,hdn,hlo,hup,hf,hΩ⟩ := he (exp k) (by linarith [add_one_le_exp k])
  have hp : 0 < ll d := by linarith [exp_pos k]
  have ha := log_lt_log (show 0 < exp (k:ℝ) / 2 by positivity) hlo
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at ha
  have h3 : (k:ℝ)/2 < log (ll d) := by
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  rcases hn d hdn hd with hlow|hhigh
  · have h4 := (log_le_log hp hup).trans (log_twice (exp_pos _))
    rw [log_exp] at h4
    have hu := (log_le_log (by linarith : 0 < log (ll d))
      (show log (ll d) ≤ 2*k by linarith)).trans (log_twice (by linarith))
    exact (not_lt.mpr (hlow.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hu) hc.le))) hf
  · rw [rpow_def_of_pos hp] at hhigh
    have h5 := exp_le_exp.mp (hhigh.trans hΩ)
    nlinarith [mul_lt_mul_of_pos_right h3 hx]

/-- Corollary 2(1) conditional on the missing construction. -/
theorem low_irrational (hb : 2 ≤ b) (build : Construction A b)
    (hc : 0 < c) (h : c < 1 / √(log 2)) (H : Low A c) : Irrational (S A b) :=
  Classical.byContradiction fun hr => low_excludes hc h H (growing_layers hb build hr)

/-- Corollary 2(2) conditional on the same missing construction. -/
theorem mixed_irrational (hb : 2 ≤ b) (build : Construction A b)
    (hc : 0 < c) (h : c < 1 / √(log 2)) (hx : 0 < ξ) (H : Mixed A c ξ) :
    Irrational (S A b) :=
  Classical.byContradiction fun hr => mixed_excludes hc h hx H (growing_layers hb build hr)
end
end E257
end

/- SmallRadixEndpoints257 -/
section
open Real Filter Finset
namespace E257.SmallRadix
noncomputable section
open scoped Classical
variable (A : Set ℕ) (b : ℕ)

/-- The missing construction. This is a definition, not a proved lemma.
    The integer sequence premise permits use of the positive tail gap.
    The final argument is failure of a witness on this one scale. -/
def Construction : Prop :=
  ∀ D : ℕ, 0 < D → (∃ u : ℕ → ℤ, ∀ m, (u m : ℝ) = D * T A b m) →
    ∀ γ β : ℝ, 0 < γ → log 2 / 2 * γ^2 < β → β < 1 →
    OnScales γ β (fun k P => ¬ Witness A P → Nonempty (Trials A b D P k))

def Growing : Prop :=
  ∀ γ β : ℝ, 0 < γ → log 2 / 2 * γ^2 < β → β < 1 →
    OnScales γ β (fun _ P => Witness A P)

variable {A b}
/-- Theorem 1 with the construction hypothesis explicit. -/
theorem growing_layers (hb : 2 ≤ b) (hc : Construction A b) (hr : ¬ Irrational (S A b)) :
    Growing A := by
  obtain ⟨D,hD,u,hu,hs⟩ := integer_tails A hb hr
  have hp : 0 < D.toNat := by omega
  have hu' (m) : (u m : ℝ) = D.toNat * T A b m := by
    rw [hu,← Int.cast_natCast,Int.toNat_of_nonneg hD.le]
  intro γ β hg hβ h1
  apply (hc _ hp ⟨u,hu'⟩ γ β hg hβ h1).mono
  intro k h X hX B hB hsize
  by_contra hn
  obtain ⟨w⟩ := h X hX B hB hsize hn
  obtain ⟨x⟩ := trials_signals hb w
  obtain ⟨v⟩ := to_sample A hb x
  apply hn (reject A hp hb u hu' _ v)
  intro m
  rw [hs,Int.toNat_of_nonneg hD.le]

theorem parameters {c : ℝ} (hc : 0 < c) (h : c < √(2 / log 2)) :
    ∃ γ β : ℝ, c < γ ∧ log 2 / 2 * γ^2 < β ∧ β < 1 := by
  obtain ⟨γ,hγ,h1⟩ := exists_between h
  have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
  have h4 : 0 < γ := hc.trans hγ
  have h5 : γ^2 < 2 / log 2 := by
    nlinarith [sq_sqrt (show 0 ≤ 2 / log 2 by positivity)]
  have h6 : log 2 / 2 * γ^2 < 1 := by linarith [(lt_div_iff₀ h2).mp h5]
  obtain ⟨β,hβ,h7⟩ := exists_between h6
  exact ⟨γ,β,hγ,hβ,h7⟩

variable {γ β c ξ : ℝ}
/-- Use the empty forbidden set. This is the common input to both corollaries. -/
theorem window_witness (hg : Growing A) (hc : 0 < c) (hγ : c < γ)
    (hβ : log 2 / 2 * γ^2 < β) (hb : β < 1) (n : ℕ) :
    ∀ᶠ k : ℕ in atTop, (3:ℝ) ≤ k ∧ ∀ Y : ℝ, (k:ℝ) ≤ Y →
      ∃ d ∈ A, n ≤ d ∧ Y/2 < ll d ∧ ll d ≤ 2*Y ∧
      c * √(log k+1) < (d.primeFactors.card:ℝ) ∧
      (d.primeFactorsList.length:ℝ) ≤ exp ((k:ℝ)^β) := by
  have hγ0 := hc.trans hγ
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (3+2*(n:ℝ)))
  filter_upwards [ht, hg γ β hγ0 hβ hb, root_margin hc hγ,
    sublinear hb (show (0:ℝ) < 1/2 by norm_num)] with k hk h hm hs
  have hk' : (3:ℝ) ≤ k := by linarith [show (0:ℝ) ≤ n by positivity]
  refine ⟨hk',?_⟩
  intro Y hy
  obtain ⟨d,hd,hhi,hω,_,hΩ,a,e,he,_,he',hf⟩ :=
    h (exp (exp Y)) (exp_le_exp.mpr (exp_le_exp.mpr hy)) ∅ (by simp)
      (by simp only [card_empty,Nat.cast_zero,scale]; positivity)
  have hh := above_Z hω he he' hf
  obtain ⟨hx,hlo,hup⟩ := window (hk'.trans hy) (show (k:ℝ)^β ≤ Y/2 by linarith) hh hhi
  have hl : 0 ≤ log k := log_nonneg (by linarith)
  refine ⟨d,hd,?_,hlo,hup,hm.trans_lt ?_,hΩ⟩
  · exact_mod_cast (show (n:ℝ) ≤ d by linarith)
  · exact (Nat.floor_lt (by positivity : 0 ≤ γ * √(log k))).mp hω

theorem low_excludes (hc : 0 < c) (h : c < √(2 / log 2)) (H : Low A c) :
    ¬ Growing A := by
  intro g
  obtain ⟨γ,β,hγ,hβ,h1⟩ := parameters hc h
  obtain ⟨n,hn⟩ := eventually_atTop.1 H
  obtain ⟨k,hk,he⟩ := (window_witness g hc hγ hβ h1 n).exists
  obtain ⟨d,hd,hdn,hlo,hup,hf,_⟩ := he k le_rfl
  have hu := (log_le_log (by linarith : 0 < ll d) hup).trans (log_twice (by linarith))
  exact (not_lt.mpr ((hn d hdn hd).trans (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt hu) hc.le))) hf

theorem mixed_excludes (hc : 0 < c) (h : c < √(2 / log 2)) (hx : 0 < ξ)
    (H : Mixed A c ξ) : ¬ Growing A := by
  intro g
  obtain ⟨γ,β,hγ,hβ,h1⟩ := parameters hc h
  obtain ⟨n,hn⟩ := eventually_atTop.1 H
  obtain ⟨k,⟨hk,he⟩,hs⟩ := ((window_witness g hc hγ hβ h1 n).and
    (sublinear h1 (show 0 < ξ/2 by positivity))).exists
  obtain ⟨d,hd,hdn,hlo,hup,hf,hΩ⟩ := he (exp k) (by linarith [add_one_le_exp k])
  have hp : 0 < ll d := by linarith [exp_pos k]
  have ha := log_lt_log (show 0 < exp (k:ℝ) / 2 by positivity) hlo
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at ha
  have h3 : (k:ℝ)/2 < log (ll d) := by
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  rcases hn d hdn hd with hlow|hhigh
  · have h4 := (log_le_log hp hup).trans (log_twice (exp_pos _))
    rw [log_exp] at h4
    have hu := (log_le_log (by linarith : 0 < log (ll d))
      (show log (ll d) ≤ 2*k by linarith)).trans (log_twice (by linarith))
    exact (not_lt.mpr (hlow.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hu) hc.le))) hf
  · rw [rpow_def_of_pos hp] at hhigh
    have h5 := exp_le_exp.mp (hhigh.trans hΩ)
    nlinarith [mul_lt_mul_of_pos_right h3 hx]

/-- Corollary 2(1) conditional on the missing construction. -/
theorem low_irrational (hb : 2 ≤ b) (build : Construction A b)
    (hc : 0 < c) (h : c < √(2 / log 2)) (H : Low A c) : Irrational (S A b) :=
  Classical.byContradiction fun hr => low_excludes hc h H (growing_layers hb build hr)

/-- Corollary 2(2) conditional on the same missing construction. -/
theorem mixed_irrational (hb : 2 ≤ b) (build : Construction A b)
    (hc : 0 < c) (h : c < √(2 / log 2)) (hx : 0 < ξ) (H : Mixed A c ξ) :
    Irrational (S A b) :=
  Classical.byContradiction fun hr => mixed_excludes hc h hx H (growing_layers hb build hr)

def Remaining : Prop :=
  ∀ (A : Set ℕ) (b : ℕ), A.Infinite → 0 ∉ A → 2 ≤ b → Construction A b

theorem conditional_conclusions (build : Remaining)
    {A : Set ℕ} {b : ℕ} (hi : A.Infinite) (h0 : 0 ∉ A) (hb : 2 ≤ b) :
    (¬ Irrational (S A b) → Growing A) ∧
    (∀ c : ℝ, 0 < c → c < √(2 / log 2) → Low A c → Irrational (S A b)) ∧
    (∀ c ξ : ℝ, 0 < c → c < √(2 / log 2) → 0 < ξ →
      Mixed A c ξ → Irrational (S A b)) := by
  have H := build A b hi h0 hb
  exact ⟨growing_layers hb H,fun _ => low_irrational hb H,fun _ _ => mixed_irrational hb H⟩
end
end E257.SmallRadix
end

/- Rates257 -/
section
namespace E257.Finish
open Finset Real Filter Grid
open scoped Classical
noncomputable section
variable {b K H R t₀ t : ℕ} {a d e β γ E : ℝ}

def up (a : ℝ) (K : ℕ) := ⌈exp ((K:ℝ)^a)⌉₊

theorem ceil_power (ha : 0 < a) (hd : a < d) (m : ℕ) (hm : 0 < m) :
    ∀ᶠ K : ℕ in atTop, (up a K:ℝ)^m ≤ exp ((K:ℝ)^d) := by
  filter_upwards [Box.sep_power hd (by positivity : 0 < (m:ℝ)*2),
    eventually_ge_atTop (1:ℕ)] with K h hk
  have hK : (1:ℝ) ≤ K := by exact_mod_cast hk
  have h1 : 1 ≤ (K:ℝ)^a := one_le_rpow hK ha.le
  have h2 : (up a K:ℝ) ≤ exp (2*(K:ℝ)^a) := by
    have h3 : (up a K:ℝ) < exp ((K:ℝ)^a)+1 := Nat.ceil_lt_add_one (exp_pos _).le
    rw [two_mul,exp_add]
    nlinarith [add_one_le_exp ((K:ℝ)^a)]
  refine (pow_le_pow_left₀ (by positivity) h2 m).trans ?_
  rw [← exp_nat_mul,← mul_assoc]
  exact exp_le_exp.mpr h

theorem polynomial (ha : 0 < a) :
    ∀ᶠ K : ℕ in atTop, (K:ℝ)+2 ≤ exp ((K:ℝ)^a) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_atTop ha).def (by norm_num : (0:ℝ) < 1/2)),
    eventually_ge_atTop (2:ℕ)] with K h hk
  have hK : (2:ℝ) ≤ K := by exact_mod_cast hk
  rw [Real.norm_of_nonneg (log_nonneg (by linarith : (1:ℝ) ≤ K)),
      Real.norm_of_nonneg (rpow_nonneg (by positivity : (0:ℝ) ≤ K) _)] at h
  refine le_trans (by nlinarith : (K:ℝ)+2 ≤ (K:ℝ)^2) ?_
  rw [← log_le_iff_le_exp (by positivity : 0 < (K:ℝ)^2),log_pow]
  push_cast; linarith

structure Rates (b K R t₀ t H : ℕ) (E U : ℝ) : Prop where
  big : 40000000000000 ≤ E
  mass : 1+Draw.mass b ≤ E
  k : (K:ℝ)+2 ≤ E
  r : (R:ℝ)+2 ≤ E
  base : (t₀:ℝ) ≤ E
  first : E^100 ≤ t
  second : t^20 ≤ H
  third : (H:ℝ)^32 ≤ U
  fourth : U^8 ≤ exp K
  ready : Box.Avail H

theorem rates (ha : 0 < a) (hd : a < d) (he : d < e) (hb : e < β) (hβ : β < 1)
    (b R t₀ : ℕ) :
    ∀ᶠ K : ℕ in atTop, Rates b K R t₀ (up d K) (up e K) (exp ((K:ℝ)^a)) (exp ((K:ℝ)^β)) := by
  have ht : Tendsto (fun K : ℕ => exp ((K:ℝ)^a)) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
  have he0 := (ha.trans hd).trans he
  obtain ⟨m,hm⟩ := eventually_atTop.1 Box.available
  filter_upwards [polynomial ha,ht.eventually (eventually_ge_atTop 40000000000000),
    ht.eventually (eventually_ge_atTop (1+Draw.mass b)),
    ht.eventually (eventually_ge_atTop ((R:ℝ)+2)),ht.eventually (eventually_ge_atTop (t₀:ℝ)),
    ceil_power ha hd 100 (by decide),ceil_power (ha.trans hd) he 20 (by decide),
    ceil_power he0 hb 32 (by decide), Box.sep_power hβ (by norm_num : (0:ℝ)<8),
    (polynomial he0),eventually_ge_atTop m] with K hk hbig hw hr ht₀ h1 h2 h3 h4 h5 h6
  have h7 : exp ((K:ℝ)^e) ≤ up e K := Nat.le_ceil _
  refine ⟨hbig,hw,hk,hr,ht₀,?_,?_,h3,?_,hm _ ?_⟩
  · exact (pow_le_pow_left₀ (exp_pos _).le (show exp ((K:ℝ)^a) ≤ up a K from Nat.le_ceil _) _).trans
      (h1.trans (Nat.le_ceil _))
  · exact_mod_cast h2.trans h7
  · rw [← exp_nat_mul]; rw [rpow_one] at h4
    apply exp_le_exp.mpr; push_cast; exact h4
  · have h8 := h5.trans h7
    exact h6.trans (Nat.cast_le.mp (by linarith : (K:ℝ) ≤ up e K))

variable {U : ℝ} (r : Rates b K R t₀ t H E U)
namespace Rates
include r
theorem E1 : 1 < E := by linarith [r.big]
theorem Et : E ≤ t := (le_self_pow₀ r.E1.le (by decide : 100 ≠ 0)).trans r.first
theorem t1 : 1 < t := by exact_mod_cast r.E1.trans_le r.Et
theorem tH : t ≤ H := (Nat.le_self_pow (by decide : 20 ≠ 0) t).trans r.second
theorem HU : (H:ℝ) ≤ U := by
  have h : (1:ℝ) ≤ H := by exact_mod_cast (by have := r.t1; have := r.tH; omega : 1 ≤ H)
  exact (le_self_pow₀ h (by decide : 32 ≠ 0)).trans r.third
theorem tU : (t:ℝ) ≤ U := (Nat.cast_le.mpr r.tH).trans r.HU
theorem high : 40000000000000 ≤ U := (r.big.trans r.Et).trans r.tU
theorem ruler : 800000 ≤ t ∧ K+2 ≤ t ∧ R+2 ≤ t ∧ t₀ ≤ t := by
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (by linarith [r.big,r.Et] : (800000:ℝ) ≤ t)
  · exact_mod_cast r.k.trans r.Et
  · exact_mod_cast r.r.trans r.Et
  · exact_mod_cast r.base.trans r.Et
end Rates
end
end E257.Finish
end

/- RowCost257 -/
section
namespace E257.Finish.Rates
open Finset Real Grid Box
open scoped Classical
noncomputable section
variable {b K H R t₀ t N s : ℕ} {E U : ℝ} (r : Rates b K R t₀ t H E U)
include r

theorem row_price (hn : (N:ℝ) ≤ E) :
    2*N*Draw.price R N K*(1+Draw.mass b) < √(t:ℝ) := by
  have h1 := r.E1
  have h2 := r.mass
  have h3 := r.k
  have h4 := r.r
  have h5 := r.big
  have h6 := Draw.mass_pos b
  have h7 : (2:ℝ) ≤ E := by linarith
  have h8 : (3:ℝ) ≤ E := by linarith
  have h9 : E^50 ≤ √(t:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact r.first
  calc
    _ ≤ E*E*(E*(E*E)^6*E^4*E^16)*E := by unfold Draw.price; gcongr
    _ = E^36 := by ring
    _ < E^50 := pow_lt_pow_right₀ h1 (by decide)
    _ ≤ _ := h9

theorem nH (hn : (N:ℝ) ≤ E) : N^10 ≤ H := by
  have h : N ≤ t := Nat.cast_le.mp (hn.trans r.Et)
  exact (Nat.pow_le_pow_left h 10).trans
    ((Nat.pow_le_pow_right (by have := r.t1; omega : 0 < t) (by decide : 10 ≤ 20)).trans r.second)

theorem numeric (hn : (N:ℝ) ≤ E) (hs : s ≤ K) :
    K+1 + 16 * factorCost s N t₀ t ≤ H ∧
    initialCost R K + factorCost s N t₀ t + 2*cutSize N K ≤ H ∧
    3*cutSize N K ≤ H ∧ 60*N*(K+1) ≤ H := by
  obtain ⟨ht,hK,hR,ht₀⟩ := r.ruler
  have ht1 : 1 ≤ t := by omega
  have ht2 : 2 ≤ t := by omega
  have hn1 := Under.one (Nat.cast_le.mp (hn.trans r.Et))
  have hk1 := Under.one (by omega : K+1 ≤ t)
  have hc : Under t 6 (cutSize N K) :=
    ((Under.one (by omega : 200000 ≤ t)).mul hn1).mul (hk1.pow 4)
  have hf : Under t 5 (factorCost s N t₀ t) := by
    have h1 := ((Under.one ht).mul (Under.one (by omega : s ≤ t))).mul (hn1.pow 2)
    have h2 := (Under.one ht2).mul ((Under.one ht₀).mul (Under.one (le_refl t)))
    exact h1.add (h2.mono ht1 (by decide)) ht2
  have hi : Under t 6 (initialCost R K) := by
    have h : K+1+(K+1)+1 ≤ t^2 := by nlinarith
    exact ((Under.one hR).mul (show Under t 2 _ from h)).pow 2
  have h1 := (Under.one (by omega : 16 ≤ t)).mul hf
  have h2 := hi.add (hf.mono ht1 (by decide)) ht2
  have h3 := (Under.one ht2).mul hc
  have h4 := (Under.one (by omega : 3 ≤ t)).mul hc
  have h5 := ((Under.one (by omega : 60 ≤ t)).mul hn1).mul hk1
  have bound {i x : ℕ} (hx : Under t i x) (h : i ≤ 20) : x ≤ H := (hx.mono ht1 h).trans r.second
  exact ⟨bound ((hk1.mono ht1 (by decide)).add h1 ht2) (by decide),
    bound (h2.add h3 ht2) (by decide),bound h4 (by decide),bound h5 (by decide)⟩

end
end E257.Finish.Rates
end

/- World257 -/
section
namespace E257.Finish
open Finset Real Grid Box
open scoped Classical
noncomputable section
variable {K H : ℕ} {P : Scale}

structure World (K H : ℕ) (P : Scale) : Prop where
  far : exp (exp K) ≤ P.X
  banned : (P.banned.card:ℝ) ≤ P.Z
  shape : P.Z = exp (log P.X / P.U)
  big : 40000000000000 ≤ P.U
  third : (H:ℝ)^32 ≤ P.U
  fourth : P.U^8 ≤ exp K
  early : K+1 ≤ H
  stage : P.s ≤ K
  high : 1000 ≤ H

namespace World
variable (w : World K H P)
include w
theorem xpos : 0 < P.X := (exp_pos _).trans_le w.far
theorem upos : 0 < P.U := by linarith [w.big]
theorem span : exp K ≤ log P.X := (le_log_iff_exp_le w.xpos).mpr w.far
theorem power : P.U^8 ≤ log P.X := w.fourth.trans w.span
theorem room : 1000*P.U ≤ log P.X := by
  apply le_trans _ w.power
  apply le_trans _ (pow_le_pow_right₀ (by linarith [w.big] : 1 ≤ P.U) (by decide : 2 ≤ 8))
  nlinarith [w.big]
theorem logbig : 1000 ≤ log P.X := by linarith [w.big,w.room]
theorem large : 100 ≤ P.X := by linarith [log_le_self w.xpos.le,w.logbig]
theorem height : (H:ℝ) ≤ P.U := by
  have h : (1:ℝ) ≤ H := by exact_mod_cast (by have := w.high; omega : 1 ≤ H)
  exact (le_self_pow₀ h (by decide : 32 ≠ 0)).trans w.third
theorem width : 1+3*(H:ℝ)^14 ≤ P.U := by
  have h : (1000:ℝ) ≤ H := by exact_mod_cast w.high
  have h1 : (H:ℝ)^15 ≤ P.U :=
    (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ H) (by decide : 15 ≤ 32)).trans w.third
  rw [pow_succ] at h1
  nlinarith [one_le_pow₀ (n:=14) (by linarith : (1:ℝ) ≤ H)]
theorem div2 : P.U ≤ log P.X / P.U^2 := by
  rw [le_div_iff₀ (pow_pos w.upos _),← pow_succ']
  exact (pow_le_pow_right₀ (by linarith [w.big] : 1 ≤ P.U) (by decide : 3 ≤ 8)).trans w.power
theorem div1 : P.U ≤ log P.X / P.U := by
  have h := w.upos
  exact w.div2.trans (div_le_div_of_nonneg_left (by linarith [w.logbig]) h
    (le_self_pow₀ (by linarith [w.big]) (by decide)))
theorem UZ : P.U ≤ P.Z := by
  rw [w.shape]
  linarith [w.div1,add_one_le_exp (log P.X / P.U)]
theorem Z1 : 1 ≤ P.Z := by linarith [w.big,w.UZ]
theorem small : log P.X / P.U ≤ log P.X / 8 :=
  div_le_div_of_nonneg_left (by linarith [w.logbig]) (by norm_num) (by linarith [w.big])
theorem Zroot : P.Z ≤ √P.X := by
  apply le_sqrt_of_sq_le
  rw [w.shape,← exp_nat_mul, ← le_log_iff_exp_le w.xpos]
  push_cast; linarith [w.small,w.logbig]
theorem shift : 2*exp (3*(H:ℝ)^14) ≤ P.Z := by
  rw [w.shape]
  refine le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith [add_one_le_exp 1])
    (exp_pos _).le) ?_
  rw [← exp_add]
  exact exp_le_exp.mpr (w.width.trans w.div1)
theorem tiny : exp ((H:ℝ)^14) ≤ P.X^(1/P.U^2) := by
  rw [Real.rpow_def_of_pos w.xpos,← mul_div_assoc,mul_one]
  apply exp_le_exp.mpr
  linarith [w.width,w.div2,show 0 ≤ (H:ℝ)^14 by positivity]
theorem depth : 2*(K+1) ≤ Sieve.depth (log P.X) := by
  apply (Nat.cast_le (α:=ℝ)).mp
  apply le_trans _ (Nat.le_ceil (100 * log (log P.X)))
  have h1 := (le_log_iff_exp_le (by linarith [w.logbig] : 0 < log P.X)).mpr w.span
  have h2 : 1 ≤ log (log P.X) := by
    rw [le_log_iff_exp_le (by linarith [w.logbig] : 0 < log P.X)]
    linarith [exp_one_lt_d9,w.logbig]
  push_cast
  linarith
end World
end
end E257.Finish
end

