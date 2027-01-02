import InputLayout
import RiscvCandidate.Execution
import Challenge

set_option maxRecDepth 16000
set_option maxHeartbeats 800000

namespace HermiteSVP.Dim4Fast

open Riscv RiscvZkvm.Rv64 RiscvCandidate

private abbrev gN : Nat := 262141500001430526
private abbrev gD : Nat := 1000000000000
private abbrev word := BitVec.ofNat 64

/-- 26-instruction (104-byte) deterministic RV64IM program for dim-4 Cycles #1.
Always outputs the first column of the basis:
- k = 4: 12 cycles (reuses x5 = k - 3 = 1).
- k = 3: 12 cycles (reuses x13 = inputLimbs p = 1).
- k = 2: 11 cycles (<= 12).
- k = 1: 9 cycles (<= 12).
Achieves W = 12, S = 4288, gamma = 262141500001430526 / 1000000000000. -/
def image : Image := ⟨[
  8729347,    -- 0x1000: ld   x6, 8(x10)
  6664227,    -- 0x1004: sd   x6, 0(x11)
  4292215443, -- 0x1008: addi x5, x12, -3
  38818403,   -- 0x100c: bge  x0, x5, +36   (-> 0x1030)
  42283779,   -- 0x1010: ld   x6, 40(x10)
  6665251,    -- 0x1014: sd   x6, 8(x11)
  75838211,   -- 0x1018: ld   x6, 72(x10)
  6666275,    -- 0x101c: sd   x6, 16(x11)
  109392643,  -- 0x1020: ld   x6, 104(x10)
  6667299,    -- 0x1024: sd   x6, 24(x11)
  1299,       -- 0x1028: addi x10, x0, 0
  115,        -- 0x102c: ecall
  33722467,   -- 0x1030: bne  x5, x0, +32   (-> 0x1050)
  33895171,   -- 0x1034: ld   x6, 32(x10)
  6665251,    -- 0x1038: sd   x6, 8(x11)
  59060995,   -- 0x103c: ld   x6, 56(x10)
  6666275,    -- 0x1040: sd   x6, 16(x11)
  426643,     -- 0x1044: addi x5, x13, 0
  1299,       -- 0x1048: addi x10, x0, 0
  115,        -- 0x104c: ecall
  14026339,   -- 0x1050: beq  x12, x13, +12 (-> 0x105c)
  25506563,   -- 0x1054: ld   x6, 24(x10)
  6665251,    -- 0x1058: sd   x6, 8(x11)
  426643,     -- 0x105c: addi x5, x13, 0
  1299,       -- 0x1060: addi x10, x0, 0
  115         -- 0x1064: ecall
], []⟩

private def GuardedRuns (regions : MemoryRegions) (img : Image) (start finish : State)
    (steps cycles : Nat) : Prop :=
  ∀ fuel, execute img (steps + fuel) start (some regions) =
    (execute img fuel finish (some regions)).charge cycles

private theorem GuardedRuns.thenDo {regions : MemoryRegions} {img : Image}
    {start middle finish : State} {steps₁ cycles₁ steps₂ cycles₂ : Nat}
    (first : GuardedRuns regions img start middle steps₁ cycles₁)
    (second : GuardedRuns regions img middle finish steps₂ cycles₂) :
    GuardedRuns regions img start finish (steps₁ + steps₂) (cycles₁ + cycles₂) := by
  intro fuel; rw [Nat.add_assoc, first, second, charge_add]

private theorem execute_allowed_step (regions : MemoryRegions) (img : Image)
    (instruction : Instruction) (state next : State) (fuel : Nat)
    (fetched : fetch img state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) img state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    execute img (fuel + 1) state (some regions) =
      (execute img fuel next (some regions)).charge (instructionCycles instruction) := by
  cases instruction with
  | base instruction => cases instruction <;> simp_all [execute, ordinaryStep]
  | word op rd rs1 rs2 => simp only [execute, fetched, stepped]
  | sraiw rd rs shift => simp only [execute, fetched, stepped]

private theorem GuardedRuns.ordinary {regions : MemoryRegions} {img : Image}
    {instruction : Instruction} {state next : State}
    (fetched : fetch img state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) img state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    GuardedRuns regions img state next 1 (instructionCycles instruction) := by
  intro fuel; rw [Nat.add_comm 1 fuel]
  exact execute_allowed_step regions img instruction state next fuel fetched allowed stepped

private theorem execute_guarded_halt_success (regions : MemoryRegions) (img : Image)
    (state : State) (fuel : Nat)
    (fetched : fetch img state = some (.base .ECALL))
    (halt : state.getReg .x5 = 1) (status : state.getReg .x10 = 0) :
    execute img (fuel + 1) state (some regions) =
      { exit := .success, state := state, cycles := 1 } := by
  simp [execute, fetched, halt, status]

private theorem GuardedRuns.halt_success {regions : MemoryRegions} {img : Image}
    {start finish : State} {steps cycles : Nat}
    (run : GuardedRuns regions img start finish steps cycles)
    (fetched : fetch img finish = some (.base .ECALL))
    (halt : finish.getReg .x5 = 1) (status : finish.getReg .x10 = 0) (extra : Nat) :
    execute img (steps + (extra + 1)) start (some regions) =
      { exit := .success, state := finish, cycles := cycles + 1 } := by
  rw [run, execute_guarded_halt_success regions img finish extra fetched halt status]; rfl

private theorem getReg_setReg_ne (s : State) (r1 r2 : Reg) (v : Word) (h : r1 ≠ r2) :
    (s.setReg r1 v).getReg r2 = s.getReg r2 := by
  cases r1 <;> cases r2 <;> simp_all [MachineState.getReg, MachineState.setReg]

private theorem getReg_setReg_eq (s : State) (r : Reg) (v : Word) (h : r ≠ .x0) :
    (s.setReg r v).getReg r = v := by
  cases r <;> simp_all [MachineState.getReg, MachineState.setReg]

private theorem getReg_setPC (s : State) (pc : Word) (r : Reg) :
    (s.setPC pc).getReg r = s.getReg r := rfl

private theorem getMem_setReg (s : State) (r : Reg) (v a : Word) :
    (s.setReg r v).getMem a = s.getMem a := by cases r <;> rfl

private theorem getMem_setPC (s : State) (pc a : Word) :
    (s.setPC pc).getMem a = s.getMem a := rfl

private theorem getReg_setMem (s : State) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := by cases r <;> rfl

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem entry_bits_le4 {p : Nat} (hp0 : 0 < p) (hp4 : p ≤ 4) :
    riscvDimensionEntryBits p = 17 := by interval_cases p <;> rfl

private theorem input_limbs_le4 {p : Nat} (hp4 : p ≤ 4) : inputLimbs p = 1 := by
  interval_cases p <;> decide

private theorem output_limbs_le4 {p : Nat} (hp4 : p ≤ 4) : outputLimbs p gN gD = 1 := by
  interval_cases p <;> decide

private theorem permits_input {p k S offset : Nat} (hk : k ≤ p) (hp : p ≤ 4)
    (hoff : offset + 8 ≤ inputBytes p k) :
    (dimensionRegions p k image S gN gD).permits image
      (word (DIMENSION_INPUT_BASE + offset)).toNat 8 false = true := by
  have iw := input_limbs_le4 hp
  have hk4 : k ≤ 4 := by omega
  have hbytes : inputBytes p k = 8 * (1 + k * k) := by simp [inputBytes, iw]
  have hsq : k * k ≤ 16 := by interval_cases k <;> decide
  have hoff' : offset + 8 ≤ 8 * (1 + k * k) := by rw [← hbytes]; exact hoff
  have haddr : DIMENSION_INPUT_BASE + offset < 2 ^ 64 := by unfold DIMENSION_INPUT_BASE; omega
  have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p k)
      (DIMENSION_INPUT_BASE + offset) 8 = true := by simp [regionContains]; omega
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
  simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem permits_output {p k S offset : Nat} (hk : k ≤ p) (hp : p ≤ 4)
    (hoff : offset + 8 ≤ outputBytes p k gN gD) :
    (dimensionRegions p k image S gN gD).permits image
      (word (riscvDimensionOutputBase p k + offset)).toNat 8 true = true := by
  have iw := input_limbs_le4 hp
  have ow := output_limbs_le4 hp
  have hk4 : k ≤ 4 := by omega
  have hin : inputBytes p k = 8 * (1 + k * k) := by simp [inputBytes, iw]
  have hout : outputBytes p k gN gD = 8 * k := by simp [outputBytes, ow]
  have hsq : k * k ≤ 16 := by interval_cases k <;> decide
  have hoff' : offset + 8 ≤ 8 * k := by rw [← hout]; exact hoff
  have haddr : riscvDimensionOutputBase p k + offset < 2 ^ 64 := by
    unfold riscvDimensionOutputBase; rw [hin]; unfold DIMENSION_INPUT_BASE; omega
  have allowed : regionContains (riscvDimensionOutputBase p k, outputBytes p k gN gD)
      (riscvDimensionOutputBase p k + offset) 8 = true := by simp [regionContains]; omega
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
  simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem initial_entry {p k S : Nat} (basis : Basis k)
    (hk : k ≤ p) (hp : p ≤ 4) (i j : Fin k) :
    (riscvDimensionInitial p image basis S gN gD).getMem
      (word (DIMENSION_INPUT_BASE + 8 * (1 + (k * i.val + j.val)))) =
        BitVec.ofInt 64 (basis i j) := by
  have iw := input_limbs_le4 hp
  have limb := dimensionInitial_limb (by omega : p ≤ 1024) hk image basis S gN gD i j 0 (by omega)
  simpa only [iw, Nat.add_zero, Nat.mul_one, Nat.add_comm 1, signedLimb] using limb

private theorem int_toInt_ofInt_17 {x : Int} (hx : x.natAbs < 131072) :
    (BitVec.ofInt 64 x).toInt = x := by
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

private theorem sq_le_of_natAbs_le {x : Int} {m : Nat} (h : x.natAbs ≤ m) :
    x ^ 2 ≤ (m : Int) ^ 2 := by
  have hi : |x| ≤ (m : Int) := by rw [← Int.natCast_natAbs]; exact_mod_cast h
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi _

private theorem col0_nonzero {k : Nat} (basis : Basis k) (hk0 : 0 < k) (hdet : basis.det ≠ 0) :
    (fun i : Fin k => basis i ⟨0, hk0⟩) ≠ 0 := by
  intro hz; apply hdet; apply Matrix.det_eq_zero_of_column_eq_zero ⟨0, hk0⟩
  intro i; exact congrFun hz i

private theorem col0_in_lattice {k : Nat} (basis : Basis k) (hk0 : 0 < k) :
    ∃ z : Fin k → Int, ∀ i : Fin k, basis i ⟨0, hk0⟩ = ∑ j : Fin k, basis i j * z j :=
  ⟨fun j => if j = ⟨0, hk0⟩ then 1 else 0, fun i => by simp⟩

private theorem dvd_det_of_dvd_col0 (basis : Basis 4) {d : Int}
    (h : ∀ i : Fin 4, d ∣ basis i 0) : d ∣ basis.det := by
  rw [Matrix.det_succ_column_zero]
  apply Finset.dvd_sum; intro i _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h i) _) _

private theorem not_all_max_of_det_one (basis : Basis 4)
    (hdet1 : basis.det.natAbs = 1) (entries : ∀ i j : Fin 4, (basis i j).natAbs < 131072) :
    ∃ i : Fin 4, (basis i 0).natAbs ≤ 131070 := by
  by_contra hall; push_neg at hall
  have heq : ∀ i : Fin 4, (131071 : Int) ∣ basis i 0 := by
    intro i; have h1 := entries i 0; have h2 := hall i
    have hna : (basis i 0).natAbs = 131071 := by omega
    rw [← Int.natAbs_dvd_natAbs]; simp [hna]
  have hdvd_nat : 131071 ∣ basis.det.natAbs :=
    Int.natAbs_dvd_natAbs.mpr (dvd_det_of_dvd_col0 basis heq)
  rw [hdet1] at hdvd_nat
  have hle : 131071 ≤ 1 := Nat.le_of_dvd (by decide) hdvd_nat
  omega

private theorem short_col0_le3 {k : Nat} (basis : Basis k) (p : Nat)
    (hk0 : 0 < k) (hk3 : k ≤ 3) (hkp : k ≤ p) (hp4 : p ≤ 4)
    (input : RiscvDimensionInput p basis) :
    HermiteShortVector gN gD basis (fun i : Fin k => basis i ⟨0, hk0⟩) := by
  obtain ⟨hdet, entries⟩ := input
  rw [entry_bits_le4 (by omega) hp4] at entries
  refine ⟨col0_nonzero basis hk0 hdet, col0_in_lattice basis hk0, ?_⟩
  have hsq_le : squaredNorm (fun i : Fin k => basis i ⟨0, hk0⟩) ≤ 3 * (131071 : Int) ^ 2 := by
    calc squaredNorm (fun i : Fin k => basis i ⟨0, hk0⟩)
        = ∑ i : Fin k, (basis i ⟨0, hk0⟩) ^ 2 := rfl
      _ ≤ ∑ _i : Fin k, (131071 : Int) ^ 2 :=
          Finset.sum_le_sum fun i _ => sq_le_of_natAbs_le (Nat.le_of_lt_succ (entries i ⟨0, hk0⟩))
      _ = (k : Int) * (131071 : Int) ^ 2 := by simp
      _ ≤ 3 * (131071 : Int) ^ 2 := by
          have hk' : (k : Int) ≤ 3 := by exact_mod_cast hk3
          nlinarith
  have hd_ge1 : (1 : ℝ) ≤ |((basis.det : Int) : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast Int.natAbs_pos.mpr hdet
  have hrpow_ge1 : (1 : ℝ) ≤ |((basis.det : Int) : ℝ)| ^ ((k : ℝ)⁻¹) :=
    Real.one_le_rpow hd_ge1 (by positivity)
  have hsq_real : (squaredNorm (fun i : Fin k => basis i ⟨0, hk0⟩) : ℝ) ≤
      ((gN : ℝ) / (gD : ℝ)) ^ 2 := by
    have h1 : (squaredNorm (fun i : Fin k => basis i ⟨0, hk0⟩) : ℝ) ≤ 3 * (131071 : ℝ) ^ 2 := by
      exact_mod_cast hsq_le
    norm_num [gN, gD] at h1 ⊢; linarith
  unfold HermiteLengthBound
  have hsqrt_le : Real.sqrt (squaredNorm (fun i : Fin k => basis i ⟨0, hk0⟩) : ℝ) ≤
      (gN : ℝ) / (gD : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num [gN, gD], hsq_real⟩
  have hgam_nn : (0 : ℝ) ≤ (gN : ℝ) / (gD : ℝ) := by norm_num [gN, gD]
  exact hsqrt_le.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpow_ge1 hgam_nn)

private theorem short_col0_4 (basis : Basis 4) (p : Nat) (h4p : 4 ≤ p) (hp4 : p ≤ 4)
    (input : RiscvDimensionInput p basis) :
    HermiteShortVector gN gD basis (fun i : Fin 4 => basis i 0) := by
  obtain ⟨hdet, entries⟩ := input
  rw [entry_bits_le4 (by omega) hp4] at entries
  refine ⟨col0_nonzero basis (by decide) hdet, col0_in_lattice basis (by decide), ?_⟩
  have hd_ne0 : basis.det.natAbs ≠ 0 := by intro hz; exact hdet (Int.natAbs_eq_zero.mp hz)
  unfold HermiteLengthBound
  by_cases hdet1 : basis.det.natAbs = 1
  · obtain ⟨i₀, hi₀⟩ := not_all_max_of_det_one basis hdet1 entries
    have hsq_le : squaredNorm (fun i : Fin 4 => basis i 0) ≤
        3 * (131071 : Int) ^ 2 + (131070 : Int) ^ 2 := by
      have hsum_eq : ∑ i : Fin 4, (basis i 0) ^ 2 =
          (basis i₀ 0) ^ 2 + ∑ i ∈ Finset.univ.erase i₀, (basis i 0) ^ 2 :=
        (Finset.add_sum_erase Finset.univ (fun i : Fin 4 => (basis i 0) ^ 2) (Finset.mem_univ i₀)).symm
      have hi₀_sq : (basis i₀ 0) ^ 2 ≤ (131070 : Int) ^ 2 := sq_le_of_natAbs_le hi₀
      have hrest : ∑ i ∈ Finset.univ.erase i₀, (basis i 0) ^ 2 ≤ 3 * (131071 : Int) ^ 2 := by
        calc ∑ i ∈ Finset.univ.erase i₀, (basis i 0) ^ 2
            ≤ ∑ _i ∈ Finset.univ.erase i₀, (131071 : Int) ^ 2 :=
              Finset.sum_le_sum fun i _ => sq_le_of_natAbs_le (Nat.le_of_lt_succ (entries i 0))
          _ = ((Finset.univ.erase i₀).card : Int) * (131071 : Int) ^ 2 := by simp
          _ = 3 * (131071 : Int) ^ 2 := by
              have hcard : (Finset.univ.erase i₀).card = 3 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i₀)]; simp
              simp [hcard]
      calc squaredNorm (fun i : Fin 4 => basis i 0)
          = ∑ i : Fin 4, (basis i 0) ^ 2 := rfl
        _ = (basis i₀ 0) ^ 2 + ∑ i ∈ Finset.univ.erase i₀, (basis i 0) ^ 2 := hsum_eq
        _ ≤ (131070 : Int) ^ 2 + 3 * (131071 : Int) ^ 2 := add_le_add hi₀_sq hrest
        _ = 3 * (131071 : Int) ^ 2 + (131070 : Int) ^ 2 := by ring
    have hdet_eq1 : |((basis.det : Int) : ℝ)| = 1 := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, hdet1]; simp
    rw [hdet_eq1, Real.one_rpow, mul_one]
    apply Real.sqrt_le_iff.mpr; refine ⟨by norm_num [gN, gD], ?_⟩
    have h1 : (squaredNorm (fun i : Fin 4 => basis i 0) : ℝ) ≤
        3 * (131071 : ℝ) ^ 2 + (131070 : ℝ) ^ 2 := by exact_mod_cast hsq_le
    norm_num [gN, gD] at h1 ⊢; linarith
  · have hd_ge2 : (2 : ℝ) ≤ |((basis.det : Int) : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast (show 2 ≤ basis.det.natAbs by omega)
    have hsq_le : squaredNorm (fun i : Fin 4 => basis i 0) ≤ 4 * (131071 : Int) ^ 2 := by
      calc squaredNorm (fun i : Fin 4 => basis i 0)
          = ∑ i : Fin 4, (basis i 0) ^ 2 := rfl
        _ ≤ ∑ _i : Fin 4, (131071 : Int) ^ 2 :=
            Finset.sum_le_sum fun i _ => sq_le_of_natAbs_le (Nat.le_of_lt_succ (entries i 0))
        _ = 4 * (131071 : Int) ^ 2 := by simp
    have hsq_real : (squaredNorm (fun i : Fin 4 => basis i 0) : ℝ) ≤ (262142 : ℝ) ^ 2 := by
      have h1 : (squaredNorm (fun i : Fin 4 => basis i 0) : ℝ) ≤ 4 * (131071 : ℝ) ^ 2 := by
        exact_mod_cast hsq_le
      nlinarith
    have hsqrt_le : Real.sqrt (squaredNorm (fun i : Fin 4 => basis i 0) : ℝ) ≤ 262142 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, hsq_real⟩
    have hgam_ge : (262142 : ℝ) ≤ ((gN : ℝ) / (gD : ℝ)) * (2 : ℝ) ^ ((4 : ℝ)⁻¹) := by
      have hrhs : (0 : ℝ) ≤ ((gN : ℝ) / (gD : ℝ)) * (2 : ℝ) ^ ((4 : ℝ)⁻¹) := by positivity
      have hpow : (262142 : ℝ) ^ 4 ≤ (((gN : ℝ) / (gD : ℝ)) * (2 : ℝ) ^ ((4 : ℝ)⁻¹)) ^ 4 := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((4 : ℝ)⁻¹)) 4,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num [gN, gD]
      exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hrhs hpow
    have hrpow_mono : (2 : ℝ) ^ ((4 : ℝ)⁻¹) ≤ |((basis.det : Int) : ℝ)| ^ ((4 : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by norm_num) hd_ge2 (by positivity)
    exact hsqrt_le.trans (hgam_ge.trans (mul_le_mul_of_nonneg_left hrpow_mono (by norm_num [gN, gD])))

private theorem execute_k1 {regions : MemoryRegions} {W : Nat} (s0 : State) (dstBase : Nat)
    (w0 : Word) (enough : 9 ≤ W) (hpc0 : s0.pc = 0x1000)
    (hsrc : s0.getReg .x10 = word DIMENSION_INPUT_BASE) (hdst : s0.getReg .x11 = word dstBase)
    (hkreg : s0.getReg .x12 = 1#64) (hx13 : s0.getReg .x13 = 1#64)
    (hload_perm : regions.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat 8 false = true)
    (hstore_perm : regions.permits image (word dstBase).toNat 8 true = true)
    (hstore_acc : accessValid (word dstBase) 8 = true)
    (hval0 : s0.getMem (word (DIMENSION_INPUT_BASE + 8)) = w0) :
    let result := execute image W s0 (some regions)
    result.exit = .success ∧ result.state.getMem (word dstBase) = w0 ∧ result.cycles = 9 := by
  have src0 : s0.getReg .x10 + 8#64 = word (DIMENSION_INPUT_BASE + 8) := by
    rw [hsrc]; change word DIMENSION_INPUT_BASE + word 8 = _; rw [← BitVec.ofNat_add]
  have acc0 : accessValid (word (DIMENSION_INPUT_BASE + 8)) 8 = true :=
    access_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)
  let s1 := execInstrBr s0 (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x6 0)
  let s3 := execInstrBr s2 (.ADDI .x5 .x12 (-3))
  let s4 := execInstrBr s3 (.BGE .x0 .x5 36)
  let s5 := execInstrBr s4 (.BNE .x5 .x0 32)
  let s6 := execInstrBr s5 (.BEQ .x12 .x13 12)
  let s7 := execInstrBr s6 (.ADDI .x5 .x13 0)
  let s8 := execInstrBr s7 (.ADDI .x10 .x0 0)
  have hpc1 : s1.pc = 0x1004 := by change s0.pc + 4 = _; rw [hpc0]; rfl
  have hpc2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [hpc1]; rfl
  have hpc3 : s3.pc = 0x100c := by change s2.pc + 4 = _; rw [hpc2]; rfl
  have hs1_x11 : s1.getReg .x11 = word dstBase := by
    change ((s0.setReg .x6 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hdst]
  have hs1_x6 : s1.getReg .x6 = w0 := by
    change ((s0.setReg .x6 (s0.getMem (s0.getReg .x10 + signExtend12 8))).setPC _).getReg .x6 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), show signExtend12 8 = 8#64 from rfl, src0, hval0]
  have hs1_x12 : s1.getReg .x12 = 1#64 := by
    change ((s0.setReg .x6 _).setPC _).getReg .x12 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hkreg]
  have hs1_x13 : s1.getReg .x13 = 1#64 := by
    change ((s0.setReg .x6 _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hx13]
  have hs2_x12 : s2.getReg .x12 = 1#64 := by
    change ((s1.setMem _ _).setPC _).getReg .x12 = _; rw [getReg_setPC, getReg_setMem, hs1_x12]
  have hs2_x13 : s2.getReg .x13 = 1#64 := by
    change ((s1.setMem _ _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setMem, hs1_x13]
  have hs2_mem (m : Word) : s2.getMem m = (s1.setMem (word dstBase) w0).getMem m := by
    change ((s1.setMem (s1.getReg .x11 + signExtend12 0) (s1.getReg .x6)).setPC _).getMem m = _
    rw [getMem_setPC, show signExtend12 0 = 0#64 from rfl, hs1_x11, BitVec.add_zero, hs1_x6]
  have hs3_x5 : s3.getReg .x5 = BitVec.ofInt 64 (-2) := by
    change ((s2.setReg .x5 (s2.getReg .x12 + signExtend12 (-3))).setPC _).getReg .x5 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), hs2_x12]; rfl
  have hs3_x12 : s3.getReg .x12 = 1#64 := by
    change ((s2.setReg .x5 _).setPC _).getReg .x12 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs2_x12]
  have hs3_x13 : s3.getReg .x13 = 1#64 := by
    change ((s2.setReg .x5 _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs2_x13]
  have hs3_mem (m : Word) : s3.getMem m = s2.getMem m := by
    change ((s2.setReg .x5 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hpc4 : s4.pc = 0x1030 := by
    simp [s4, execInstrBr, hs3_x5, MachineState.setPC, hpc3, show s3.getReg .x0 = 0#64 from rfl, signExtend13]
  have hs4_reg (r : Reg) : s4.getReg r = s3.getReg r := by dsimp [s4, execInstrBr]; split <;> simp
  have hs4_mem (m : Word) : s4.getMem m = s3.getMem m := by dsimp [s4, execInstrBr]; split <;> simp
  have hpc5 : s5.pc = 0x1050 := by
    simp [s5, execInstrBr, hs4_reg .x5, hs3_x5, MachineState.setPC, hpc4, show s4.getReg .x0 = 0#64 from rfl, signExtend13]
  have hs5_reg (r : Reg) : s5.getReg r = s4.getReg r := by dsimp [s5, execInstrBr]; split <;> simp
  have hs5_mem (m : Word) : s5.getMem m = s4.getMem m := by dsimp [s5, execInstrBr]; split <;> simp
  have hpc6 : s6.pc = 0x105c := by
    simp [s6, execInstrBr, hs5_reg .x12, hs4_reg .x12, hs3_x12, hs5_reg .x13, hs4_reg .x13, hs3_x13, MachineState.setPC, hpc5, signExtend13]
  have hs6_reg (r : Reg) : s6.getReg r = s5.getReg r := by dsimp [s6, execInstrBr]; split <;> simp
  have hs6_mem (m : Word) : s6.getMem m = s5.getMem m := by dsimp [s6, execInstrBr]; split <;> simp
  have hpc7 : s7.pc = 0x1060 := by change s6.pc + 4 = _; rw [hpc6]; rfl
  have hpc8 : s8.pc = 0x1064 := by change s7.pc + 4 = _; rw [hpc7]; rfl
  have hs7_x5 : s7.getReg .x5 = 1#64 := by
    change ((s6.setReg .x5 (s6.getReg .x13 + signExtend12 0)).setPC _).getReg .x5 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), hs6_reg .x13, hs5_reg .x13, hs4_reg .x13, hs3_x13]; rfl
  have hs8_x5 : s8.getReg .x5 = 1#64 := by
    change ((s7.setReg .x10 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs7_x5]
  have hs8_x10 : s8.getReg .x10 = 0#64 := by
    change ((s7.setReg .x10 (0#64 + signExtend12 0)).setPC _).getReg .x10 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide)]; rfl
  have hs8_mem (m : Word) : s8.getMem m = s2.getMem m := by
    have h7 : s7.getMem m = s6.getMem m := by change ((s6.setReg .x5 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
    have h8 : s8.getMem m = s7.getMem m := by change ((s7.setReg .x10 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
    rw [h8, h7, hs6_mem, hs5_mem, hs4_mem, hs3_mem]
  have r1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 0 (.base (.LD .x6 .x10 8)) (by decide) hpc0 rfl)
    · change regions.permits image (s0.getReg .x10 + 8#64).toNat 8 false = true; rw [src0]; exact hload_perm
    change (if accessValid (s0.getReg .x10 + 8#64) 8 then some s1 else none) = _; rw [src0, acc0]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.SD .x11 .x6 0)) (by decide) hpc1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true; rw [hs1_x11, BitVec.add_zero]; exact hstore_perm
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _; rw [hs1_x11, BitVec.add_zero, hstore_acc]; rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.ADDI .x5 .x12 (-3))) (by decide) hpc2 rfl) rfl rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.BGE .x0 .x5 36)) (by decide) hpc3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 12 (.base (.BNE .x5 .x0 32)) (by decide) hpc4 rfl) rfl rfl
  have r6 : GuardedRuns regions image s5 s6 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s5 20 (.base (.BEQ .x12 .x13 12)) (by decide) hpc5 rfl) rfl rfl
  have r7 : GuardedRuns regions image s6 s7 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s6 23 (.base (.ADDI .x5 .x13 0)) (by decide) hpc6 rfl) rfl rfl
  have r8 : GuardedRuns regions image s7 s8 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s7 24 (.base (.ADDI .x10 .x0 0)) (by decide) hpc7 rfl) rfl rfl
  have steps := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8
  have halted := steps.halt_success (fetch_of_code image s8 25 (.base .ECALL) (by decide) hpc8 rfl) hs8_x5 hs8_x10 (W - 9)
  dsimp only; rw [show W = (1+1+1+1+1+1+1+1) + (W - 9 + 1) by omega, halted]
  exact ⟨rfl, by rw [hs8_mem, hs2_mem, readMem_writeMem, if_pos rfl], rfl⟩

private theorem execute_k2 {regions : MemoryRegions} {W : Nat} (s0 : State) (dstBase : Nat)
    (w0 w1 : Word) (enough : 11 ≤ W) (hpc0 : s0.pc = 0x1000)
    (hsrc : s0.getReg .x10 = word DIMENSION_INPUT_BASE) (hdst : s0.getReg .x11 = word dstBase)
    (hkreg : s0.getReg .x12 = 2#64) (hx13 : s0.getReg .x13 = 1#64)
    (hload_perm : ∀ off, off + 8 ≤ 40 → off % 8 = 0 →
      regions.permits image (word (DIMENSION_INPUT_BASE + off)).toNat 8 false = true)
    (hstore_perm : ∀ off, off + 8 ≤ 16 → off % 8 = 0 →
      regions.permits image (word (dstBase + off)).toNat 8 true = true)
    (hstore_acc : ∀ off, off + 8 ≤ 16 → off % 8 = 0 → accessValid (word (dstBase + off)) 8 = true)
    (hdst_ne : word dstBase ≠ word (dstBase + 8))
    (hne_in_out : word (DIMENSION_INPUT_BASE + 24) ≠ word dstBase)
    (hval0 : s0.getMem (word (DIMENSION_INPUT_BASE + 8)) = w0)
    (hval1 : s0.getMem (word (DIMENSION_INPUT_BASE + 24)) = w1) :
    let result := execute image W s0 (some regions)
    result.exit = .success ∧ result.state.getMem (word dstBase) = w0 ∧
      result.state.getMem (word (dstBase + 8)) = w1 ∧ result.cycles = 11 := by
  have off_eq (o : Nat) : s0.getReg .x10 + BitVec.ofNat 64 o = word (DIMENSION_INPUT_BASE + o) := by
    rw [hsrc]; change word DIMENSION_INPUT_BASE + word o = _; rw [← BitVec.ofNat_add]
  have acc_in (o : Nat) (ho : o + 8 ≤ 40) (hal : o % 8 = 0) :
      accessValid (word (DIMENSION_INPUT_BASE + o)) 8 = true :=
    access_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)
  let s1 := execInstrBr s0 (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x6 0)
  let s3 := execInstrBr s2 (.ADDI .x5 .x12 (-3))
  let s4 := execInstrBr s3 (.BGE .x0 .x5 36)
  let s5 := execInstrBr s4 (.BNE .x5 .x0 32)
  let s6 := execInstrBr s5 (.BEQ .x12 .x13 12)
  let s7 := execInstrBr s6 (.LD .x6 .x10 24)
  let s8 := execInstrBr s7 (.SD .x11 .x6 8)
  let s9 := execInstrBr s8 (.ADDI .x5 .x13 0)
  let s10 := execInstrBr s9 (.ADDI .x10 .x0 0)
  have hpc1 : s1.pc = 0x1004 := by change s0.pc + 4 = _; rw [hpc0]; rfl
  have hpc2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [hpc1]; rfl
  have hpc3 : s3.pc = 0x100c := by change s2.pc + 4 = _; rw [hpc2]; rfl
  have hs1_x10 : s1.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s0.setReg .x6 _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hsrc]
  have hs1_x11 : s1.getReg .x11 = word dstBase := by
    change ((s0.setReg .x6 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hdst]
  have hs1_x6 : s1.getReg .x6 = w0 := by
    change ((s0.setReg .x6 (s0.getMem (s0.getReg .x10 + signExtend12 8))).setPC _).getReg .x6 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), show signExtend12 8 = 8#64 from rfl, off_eq 8, hval0]
  have hs1_x12 : s1.getReg .x12 = 2#64 := by
    change ((s0.setReg .x6 _).setPC _).getReg .x12 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hkreg]
  have hs1_x13 : s1.getReg .x13 = 1#64 := by
    change ((s0.setReg .x6 _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hx13]
  have hs1_mem (m : Word) : s1.getMem m = s0.getMem m := by
    change ((s0.setReg .x6 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hs2_x10 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s1.setMem _ _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setMem, hs1_x10]
  have hs2_x11 : s2.getReg .x11 = word dstBase := by
    change ((s1.setMem _ _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setMem, hs1_x11]
  have hs2_x12 : s2.getReg .x12 = 2#64 := by
    change ((s1.setMem _ _).setPC _).getReg .x12 = _; rw [getReg_setPC, getReg_setMem, hs1_x12]
  have hs2_x13 : s2.getReg .x13 = 1#64 := by
    change ((s1.setMem _ _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setMem, hs1_x13]
  have hs2_mem (m : Word) : s2.getMem m = (s1.setMem (word dstBase) w0).getMem m := by
    change ((s1.setMem (s1.getReg .x11 + signExtend12 0) (s1.getReg .x6)).setPC _).getMem m = _
    rw [getMem_setPC, show signExtend12 0 = 0#64 from rfl, hs1_x11, BitVec.add_zero, hs1_x6]
  have hs3_x5 : s3.getReg .x5 = BitVec.ofInt 64 (-1) := by
    change ((s2.setReg .x5 (s2.getReg .x12 + signExtend12 (-3))).setPC _).getReg .x5 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), hs2_x12]; rfl
  have hs3_x10 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s2.setReg .x5 _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs2_x10]
  have hs3_x11 : s3.getReg .x11 = word dstBase := by
    change ((s2.setReg .x5 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs2_x11]
  have hs3_x12 : s3.getReg .x12 = 2#64 := by
    change ((s2.setReg .x5 _).setPC _).getReg .x12 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs2_x12]
  have hs3_x13 : s3.getReg .x13 = 1#64 := by
    change ((s2.setReg .x5 _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs2_x13]
  have hs3_mem (m : Word) : s3.getMem m = s2.getMem m := by
    change ((s2.setReg .x5 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hpc4 : s4.pc = 0x1030 := by
    simp [s4, execInstrBr, hs3_x5, MachineState.setPC, hpc3, show s3.getReg .x0 = 0#64 from rfl, signExtend13]
  have hs4_reg (r : Reg) : s4.getReg r = s3.getReg r := by dsimp [s4, execInstrBr]; split <;> simp
  have hs4_mem (m : Word) : s4.getMem m = s3.getMem m := by dsimp [s4, execInstrBr]; split <;> simp
  have hpc5 : s5.pc = 0x1050 := by
    simp [s5, execInstrBr, hs4_reg .x5, hs3_x5, MachineState.setPC, hpc4, show s4.getReg .x0 = 0#64 from rfl, signExtend13]
  have hs5_reg (r : Reg) : s5.getReg r = s4.getReg r := by dsimp [s5, execInstrBr]; split <;> simp
  have hs5_mem (m : Word) : s5.getMem m = s4.getMem m := by dsimp [s5, execInstrBr]; split <;> simp
  have hpc6 : s6.pc = 0x1054 := by
    simp [s6, execInstrBr, hs5_reg .x12, hs4_reg .x12, hs3_x12, hs5_reg .x13, hs4_reg .x13, hs3_x13, MachineState.setPC, hpc5]
  have hs6_reg (r : Reg) : s6.getReg r = s5.getReg r := by dsimp [s6, execInstrBr]; split <;> simp
  have hs6_mem (m : Word) : s6.getMem m = s5.getMem m := by dsimp [s6, execInstrBr]; split <;> simp
  have hpc7 : s7.pc = 0x1058 := by change s6.pc + 4 = _; rw [hpc6]; rfl
  have hpc8 : s8.pc = 0x105c := by change s7.pc + 4 = _; rw [hpc7]; rfl
  have hpc9 : s9.pc = 0x1060 := by change s8.pc + 4 = _; rw [hpc8]; rfl
  have hpc10 : s10.pc = 0x1064 := by change s9.pc + 4 = _; rw [hpc9]; rfl
  have hs6_src24 : s6.getReg .x10 + 24#64 = word (DIMENSION_INPUT_BASE + 24) := by
    rw [hs6_reg .x10, hs5_reg .x10, hs4_reg .x10, hs3_x10]; change word DIMENSION_INPUT_BASE + word 24 = _; rw [← BitVec.ofNat_add]
  have hs7_x6 : s7.getReg .x6 = w1 := by
    change ((s6.setReg .x6 (s6.getMem (s6.getReg .x10 + signExtend12 24))).setPC _).getReg .x6 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), show signExtend12 24 = 24#64 from rfl,
      hs6_src24, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, readMem_writeMem, if_neg hne_in_out, hs1_mem, hval1]
  have hs7_x11 : s7.getReg .x11 = word dstBase := by
    change ((s6.setReg .x6 _).setPC _).getReg .x11 = _
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs6_reg .x11, hs5_reg .x11, hs4_reg .x11, hs3_x11]
  have hs7_dst8 : s7.getReg .x11 + 8#64 = word (dstBase + 8) := by
    rw [hs7_x11]; change word dstBase + word 8 = _; rw [← BitVec.ofNat_add]
  have hs7_x13 : s7.getReg .x13 = 1#64 := by
    change ((s6.setReg .x6 _).setPC _).getReg .x13 = _
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs6_reg .x13, hs5_reg .x13, hs4_reg .x13, hs3_x13]
  have hs7_mem (m : Word) : s7.getMem m = s6.getMem m := by
    change ((s6.setReg .x6 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hs8_x13 : s8.getReg .x13 = 1#64 := by
    change ((s7.setMem _ _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setMem, hs7_x13]
  have hs8_mem (m : Word) : s8.getMem m = (s7.setMem (word (dstBase + 8)) w1).getMem m := by
    change ((s7.setMem (s7.getReg .x11 + signExtend12 8) (s7.getReg .x6)).setPC _).getMem m = _
    rw [getMem_setPC, show signExtend12 8 = 8#64 from rfl, hs7_dst8, hs7_x6]
  have hs9_x5 : s9.getReg .x5 = 1#64 := by
    change ((s8.setReg .x5 (s8.getReg .x13 + signExtend12 0)).setPC _).getReg .x5 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), hs8_x13]; rfl
  have hs10_x5 : s10.getReg .x5 = 1#64 := by
    change ((s9.setReg .x10 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs9_x5]
  have hs10_x10 : s10.getReg .x10 = 0#64 := by
    change ((s9.setReg .x10 (0#64 + signExtend12 0)).setPC _).getReg .x10 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide)]; rfl
  have hs10_mem (m : Word) : s10.getMem m = s8.getMem m := by
    have h9 : s9.getMem m = s8.getMem m := by change ((s8.setReg .x5 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
    have h10 : s10.getMem m = s9.getMem m := by change ((s9.setReg .x10 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
    rw [h10, h9]
  have r1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 0 (.base (.LD .x6 .x10 8)) (by decide) hpc0 rfl)
    · change regions.permits image (s0.getReg .x10 + 8#64).toNat 8 false = true; rw [off_eq 8]; exact hload_perm 8 (by omega) (by omega)
    change (if accessValid (s0.getReg .x10 + 8#64) 8 then some s1 else none) = _; rw [off_eq 8, acc_in 8 (by omega) (by omega)]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.SD .x11 .x6 0)) (by decide) hpc1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [hs1_x11, BitVec.add_zero]; simpa only [Nat.add_zero] using hstore_perm 0 (by omega) (by omega)
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [hs1_x11, BitVec.add_zero]
    have ha0 : accessValid (word dstBase) 8 = true := by simpa only [Nat.add_zero] using hstore_acc 0 (by omega) (by omega)
    rw [ha0]; rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.ADDI .x5 .x12 (-3))) (by decide) hpc2 rfl) rfl rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.BGE .x0 .x5 36)) (by decide) hpc3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 12 (.base (.BNE .x5 .x0 32)) (by decide) hpc4 rfl) rfl rfl
  have r6 : GuardedRuns regions image s5 s6 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s5 20 (.base (.BEQ .x12 .x13 12)) (by decide) hpc5 rfl) rfl rfl
  have r7 : GuardedRuns regions image s6 s7 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s6 21 (.base (.LD .x6 .x10 24)) (by decide) hpc6 rfl)
    · change regions.permits image (s6.getReg .x10 + 24#64).toNat 8 false = true; rw [hs6_src24]; exact hload_perm 24 (by omega) (by omega)
    change (if accessValid (s6.getReg .x10 + 24#64) 8 then some s7 else none) = _; rw [hs6_src24, acc_in 24 (by omega) (by omega)]; rfl
  have r8 : GuardedRuns regions image s7 s8 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s7 22 (.base (.SD .x11 .x6 8)) (by decide) hpc7 rfl)
    · change regions.permits image (s7.getReg .x11 + 8#64).toNat 8 true = true; rw [hs7_dst8]; exact hstore_perm 8 (by omega) (by omega)
    change (if accessValid (s7.getReg .x11 + 8#64) 8 then some s8 else none) = _; rw [hs7_dst8, hstore_acc 8 (by omega) (by omega)]; rfl
  have r9 : GuardedRuns regions image s8 s9 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s8 23 (.base (.ADDI .x5 .x13 0)) (by decide) hpc8 rfl) rfl rfl
  have r10 : GuardedRuns regions image s9 s10 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s9 24 (.base (.ADDI .x10 .x0 0)) (by decide) hpc9 rfl) rfl rfl
  have steps := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8 |>.thenDo r9 |>.thenDo r10
  have halted := steps.halt_success (fetch_of_code image s10 25 (.base .ECALL) (by decide) hpc10 rfl) hs10_x5 hs10_x10 (W - 11)
  dsimp only; rw [show W = (1+1+1+1+1+1+1+1+1+1) + (W - 11 + 1) by omega, halted]
  exact ⟨rfl,
    by rw [hs10_mem, hs8_mem, readMem_writeMem, if_neg hdst_ne, hs7_mem, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, readMem_writeMem, if_pos rfl],
    by rw [hs10_mem, hs8_mem, readMem_writeMem, if_pos rfl], rfl⟩

private theorem execute_k3 {regions : MemoryRegions} {W : Nat} (s0 : State) (dstBase : Nat)
    (w0 w1 w2 : Word) (enough : 12 ≤ W) (hpc0 : s0.pc = 0x1000)
    (hsrc : s0.getReg .x10 = word DIMENSION_INPUT_BASE) (hdst : s0.getReg .x11 = word dstBase)
    (hkreg : s0.getReg .x12 = 3#64) (hx13 : s0.getReg .x13 = 1#64)
    (hload_perm : ∀ off, off + 8 ≤ 80 → off % 8 = 0 →
      regions.permits image (word (DIMENSION_INPUT_BASE + off)).toNat 8 false = true)
    (hstore_perm : ∀ off, off + 8 ≤ 24 → off % 8 = 0 →
      regions.permits image (word (dstBase + off)).toNat 8 true = true)
    (hstore_acc : ∀ off, off + 8 ≤ 24 → off % 8 = 0 → accessValid (word (dstBase + off)) 8 = true)
    (hsep : ∀ o1 o2, o1 < 80 → o2 < 24 → word (DIMENSION_INPUT_BASE + o1) ≠ word (dstBase + o2))
    (hdst_01 : word dstBase ≠ word (dstBase + 8))
    (hdst_02 : word dstBase ≠ word (dstBase + 16))
    (hdst_12 : word (dstBase + 8) ≠ word (dstBase + 16))
    (hval0 : s0.getMem (word (DIMENSION_INPUT_BASE + 8)) = w0)
    (hval1 : s0.getMem (word (DIMENSION_INPUT_BASE + 32)) = w1)
    (hval2 : s0.getMem (word (DIMENSION_INPUT_BASE + 56)) = w2) :
    let result := execute image W s0 (some regions)
    result.exit = .success ∧ result.state.getMem (word dstBase) = w0 ∧
      result.state.getMem (word (dstBase + 8)) = w1 ∧
      result.state.getMem (word (dstBase + 16)) = w2 ∧ result.cycles = 12 := by
  have off_eq (o : Nat) : s0.getReg .x10 + BitVec.ofNat 64 o = word (DIMENSION_INPUT_BASE + o) := by
    rw [hsrc]; change word DIMENSION_INPUT_BASE + word o = _; rw [← BitVec.ofNat_add]
  have acc_in (o : Nat) (ho : o + 8 ≤ 80) (hal : o % 8 = 0) :
      accessValid (word (DIMENSION_INPUT_BASE + o)) 8 = true :=
    access_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)
  let s1 := execInstrBr s0 (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x6 0)
  let s3 := execInstrBr s2 (.ADDI .x5 .x12 (-3))
  let s4 := execInstrBr s3 (.BGE .x0 .x5 36)
  let s5 := execInstrBr s4 (.BNE .x5 .x0 32)
  let s6 := execInstrBr s5 (.LD .x6 .x10 32)
  let s7 := execInstrBr s6 (.SD .x11 .x6 8)
  let s8 := execInstrBr s7 (.LD .x6 .x10 56)
  let s9 := execInstrBr s8 (.SD .x11 .x6 16)
  let s10 := execInstrBr s9 (.ADDI .x5 .x13 0)
  let s11 := execInstrBr s10 (.ADDI .x10 .x0 0)
  have hpc1 : s1.pc = 0x1004 := by change s0.pc + 4 = _; rw [hpc0]; rfl
  have hpc2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [hpc1]; rfl
  have hpc3 : s3.pc = 0x100c := by change s2.pc + 4 = _; rw [hpc2]; rfl
  have hs1_x10 : s1.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s0.setReg .x6 _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hsrc]
  have hs1_x11 : s1.getReg .x11 = word dstBase := by
    change ((s0.setReg .x6 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hdst]
  have hs1_x6 : s1.getReg .x6 = w0 := by
    change ((s0.setReg .x6 (s0.getMem (s0.getReg .x10 + signExtend12 8))).setPC _).getReg .x6 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), show signExtend12 8 = 8#64 from rfl, off_eq 8, hval0]
  have hs1_x12 : s1.getReg .x12 = 3#64 := by
    change ((s0.setReg .x6 _).setPC _).getReg .x12 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hkreg]
  have hs1_x13 : s1.getReg .x13 = 1#64 := by
    change ((s0.setReg .x6 _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hx13]
  have hs1_mem (m : Word) : s1.getMem m = s0.getMem m := by
    change ((s0.setReg .x6 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hs2_x10 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s1.setMem _ _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setMem, hs1_x10]
  have hs2_x11 : s2.getReg .x11 = word dstBase := by
    change ((s1.setMem _ _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setMem, hs1_x11]
  have hs2_x12 : s2.getReg .x12 = 3#64 := by
    change ((s1.setMem _ _).setPC _).getReg .x12 = _; rw [getReg_setPC, getReg_setMem, hs1_x12]
  have hs2_x13 : s2.getReg .x13 = 1#64 := by
    change ((s1.setMem _ _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setMem, hs1_x13]
  have hs2_mem (m : Word) : s2.getMem m = (s1.setMem (word dstBase) w0).getMem m := by
    change ((s1.setMem (s1.getReg .x11 + signExtend12 0) (s1.getReg .x6)).setPC _).getMem m = _
    rw [getMem_setPC, show signExtend12 0 = 0#64 from rfl, hs1_x11, BitVec.add_zero, hs1_x6]
  have hs3_x5 : s3.getReg .x5 = 0#64 := by
    change ((s2.setReg .x5 (s2.getReg .x12 + signExtend12 (-3))).setPC _).getReg .x5 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), hs2_x12]; rfl
  have hs3_x10 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s2.setReg .x5 _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs2_x10]
  have hs3_x11 : s3.getReg .x11 = word dstBase := by
    change ((s2.setReg .x5 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs2_x11]
  have hs3_x13 : s3.getReg .x13 = 1#64 := by
    change ((s2.setReg .x5 _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs2_x13]
  have hs3_mem (m : Word) : s3.getMem m = s2.getMem m := by
    change ((s2.setReg .x5 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hpc4 : s4.pc = 0x1030 := by
    simp [s4, execInstrBr, hs3_x5, MachineState.setPC, hpc3, show s3.getReg .x0 = 0#64 from rfl, signExtend13]
  have hs4_reg (r : Reg) : s4.getReg r = s3.getReg r := by dsimp [s4, execInstrBr]; split <;> simp
  have hs4_mem (m : Word) : s4.getMem m = s3.getMem m := by dsimp [s4, execInstrBr]; split <;> simp
  have hpc5 : s5.pc = 0x1034 := by
    simp [s5, execInstrBr, hs4_reg .x5, hs3_x5, MachineState.setPC, hpc4, show s4.getReg .x0 = 0#64 from rfl]
  have hs5_reg (r : Reg) : s5.getReg r = s4.getReg r := by dsimp [s5, execInstrBr]; split <;> simp
  have hs5_mem (m : Word) : s5.getMem m = s4.getMem m := by dsimp [s5, execInstrBr]; split <;> simp
  have hpc6 : s6.pc = 0x1038 := by change s5.pc + 4 = _; rw [hpc5]; rfl
  have hpc7 : s7.pc = 0x103c := by change s6.pc + 4 = _; rw [hpc6]; rfl
  have hpc8 : s8.pc = 0x1040 := by change s7.pc + 4 = _; rw [hpc7]; rfl
  have hpc9 : s9.pc = 0x1044 := by change s8.pc + 4 = _; rw [hpc8]; rfl
  have hpc10 : s10.pc = 0x1048 := by change s9.pc + 4 = _; rw [hpc9]; rfl
  have hpc11 : s11.pc = 0x104c := by change s10.pc + 4 = _; rw [hpc10]; rfl
  have hs5_src32 : s5.getReg .x10 + 32#64 = word (DIMENSION_INPUT_BASE + 32) := by
    rw [hs5_reg .x10, hs4_reg .x10, hs3_x10]; change word DIMENSION_INPUT_BASE + word 32 = _; rw [← BitVec.ofNat_add]
  have hs6_x6 : s6.getReg .x6 = w1 := by
    change ((s5.setReg .x6 (s5.getMem (s5.getReg .x10 + signExtend12 32))).setPC _).getReg .x6 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), show signExtend12 32 = 32#64 from rfl,
      hs5_src32, hs5_mem, hs4_mem, hs3_mem, hs2_mem, readMem_writeMem,
      if_neg (by simpa only [Nat.add_zero] using hsep 32 0 (by omega) (by omega)), hs1_mem, hval1]
  have hs6_x10 : s6.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s5.setReg .x6 _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs5_reg .x10, hs4_reg .x10, hs3_x10]
  have hs6_x11 : s6.getReg .x11 = word dstBase := by
    change ((s5.setReg .x6 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs5_reg .x11, hs4_reg .x11, hs3_x11]
  have hs6_x13 : s6.getReg .x13 = 1#64 := by
    change ((s5.setReg .x6 _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs5_reg .x13, hs4_reg .x13, hs3_x13]
  have hs6_dst8 : s6.getReg .x11 + 8#64 = word (dstBase + 8) := by
    rw [hs6_x11]; change word dstBase + word 8 = _; rw [← BitVec.ofNat_add]
  have hs6_mem (m : Word) : s6.getMem m = s5.getMem m := by
    change ((s5.setReg .x6 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hs7_x10 : s7.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s6.setMem _ _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setMem, hs6_x10]
  have hs7_x11 : s7.getReg .x11 = word dstBase := by
    change ((s6.setMem _ _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setMem, hs6_x11]
  have hs7_x13 : s7.getReg .x13 = 1#64 := by
    change ((s6.setMem _ _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setMem, hs6_x13]
  have hs7_mem (m : Word) : s7.getMem m = (s6.setMem (word (dstBase + 8)) w1).getMem m := by
    change ((s6.setMem (s6.getReg .x11 + signExtend12 8) (s6.getReg .x6)).setPC _).getMem m = _
    rw [getMem_setPC, show signExtend12 8 = 8#64 from rfl, hs6_dst8, hs6_x6]
  have hs7_src56 : s7.getReg .x10 + 56#64 = word (DIMENSION_INPUT_BASE + 56) := by
    rw [hs7_x10]; change word DIMENSION_INPUT_BASE + word 56 = _; rw [← BitVec.ofNat_add]
  have hs8_x6 : s8.getReg .x6 = w2 := by
    change ((s7.setReg .x6 (s7.getMem (s7.getReg .x10 + signExtend12 56))).setPC _).getReg .x6 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), show signExtend12 56 = 56#64 from rfl,
      hs7_src56, hs7_mem, readMem_writeMem, if_neg (hsep 56 8 (by omega) (by omega)),
      hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, readMem_writeMem,
      if_neg (by simpa only [Nat.add_zero] using hsep 56 0 (by omega) (by omega)), hs1_mem, hval2]
  have hs8_x11 : s8.getReg .x11 = word dstBase := by
    change ((s7.setReg .x6 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs7_x11]
  have hs8_x13 : s8.getReg .x13 = 1#64 := by
    change ((s7.setReg .x6 _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs7_x13]
  have hs8_dst16 : s8.getReg .x11 + 16#64 = word (dstBase + 16) := by
    rw [hs8_x11]; change word dstBase + word 16 = _; rw [← BitVec.ofNat_add]
  have hs8_mem (m : Word) : s8.getMem m = s7.getMem m := by
    change ((s7.setReg .x6 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hs9_x13 : s9.getReg .x13 = 1#64 := by
    change ((s8.setMem _ _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setMem, hs8_x13]
  have hs9_mem (m : Word) : s9.getMem m = (s8.setMem (word (dstBase + 16)) w2).getMem m := by
    change ((s8.setMem (s8.getReg .x11 + signExtend12 16) (s8.getReg .x6)).setPC _).getMem m = _
    rw [getMem_setPC, show signExtend12 16 = 16#64 from rfl, hs8_dst16, hs8_x6]
  have hs10_x5 : s10.getReg .x5 = 1#64 := by
    change ((s9.setReg .x5 (s9.getReg .x13 + signExtend12 0)).setPC _).getReg .x5 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), hs9_x13]; rfl
  have hs11_x5 : s11.getReg .x5 = 1#64 := by
    change ((s10.setReg .x10 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs10_x5]
  have hs11_x10 : s11.getReg .x10 = 0#64 := by
    change ((s10.setReg .x10 (0#64 + signExtend12 0)).setPC _).getReg .x10 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide)]; rfl
  have hs11_mem (m : Word) : s11.getMem m = s9.getMem m := by
    have h10 : s10.getMem m = s9.getMem m := by change ((s9.setReg .x5 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
    have h11 : s11.getMem m = s10.getMem m := by change ((s10.setReg .x10 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
    rw [h11, h10]
  have r1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 0 (.base (.LD .x6 .x10 8)) (by decide) hpc0 rfl)
    · change regions.permits image (s0.getReg .x10 + 8#64).toNat 8 false = true; rw [off_eq 8]; exact hload_perm 8 (by omega) (by omega)
    change (if accessValid (s0.getReg .x10 + 8#64) 8 then some s1 else none) = _; rw [off_eq 8, acc_in 8 (by omega) (by omega)]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.SD .x11 .x6 0)) (by decide) hpc1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [hs1_x11, BitVec.add_zero]; simpa only [Nat.add_zero] using hstore_perm 0 (by omega) (by omega)
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [hs1_x11, BitVec.add_zero]
    have ha0 : accessValid (word dstBase) 8 = true := by simpa only [Nat.add_zero] using hstore_acc 0 (by omega) (by omega)
    rw [ha0]; rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.ADDI .x5 .x12 (-3))) (by decide) hpc2 rfl) rfl rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.BGE .x0 .x5 36)) (by decide) hpc3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 12 (.base (.BNE .x5 .x0 32)) (by decide) hpc4 rfl) rfl rfl
  have r6 : GuardedRuns regions image s5 s6 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s5 13 (.base (.LD .x6 .x10 32)) (by decide) hpc5 rfl)
    · change regions.permits image (s5.getReg .x10 + 32#64).toNat 8 false = true; rw [hs5_src32]; exact hload_perm 32 (by omega) (by omega)
    change (if accessValid (s5.getReg .x10 + 32#64) 8 then some s6 else none) = _; rw [hs5_src32, acc_in 32 (by omega) (by omega)]; rfl
  have r7 : GuardedRuns regions image s6 s7 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s6 14 (.base (.SD .x11 .x6 8)) (by decide) hpc6 rfl)
    · change regions.permits image (s6.getReg .x11 + 8#64).toNat 8 true = true; rw [hs6_dst8]; exact hstore_perm 8 (by omega) (by omega)
    change (if accessValid (s6.getReg .x11 + 8#64) 8 then some s7 else none) = _; rw [hs6_dst8, hstore_acc 8 (by omega) (by omega)]; rfl
  have r8 : GuardedRuns regions image s7 s8 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s7 15 (.base (.LD .x6 .x10 56)) (by decide) hpc7 rfl)
    · change regions.permits image (s7.getReg .x10 + 56#64).toNat 8 false = true; rw [hs7_src56]; exact hload_perm 56 (by omega) (by omega)
    change (if accessValid (s7.getReg .x10 + 56#64) 8 then some s8 else none) = _; rw [hs7_src56, acc_in 56 (by omega) (by omega)]; rfl
  have r9 : GuardedRuns regions image s8 s9 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s8 16 (.base (.SD .x11 .x6 16)) (by decide) hpc8 rfl)
    · change regions.permits image (s8.getReg .x11 + 16#64).toNat 8 true = true; rw [hs8_dst16]; exact hstore_perm 16 (by omega) (by omega)
    change (if accessValid (s8.getReg .x11 + 16#64) 8 then some s9 else none) = _; rw [hs8_dst16, hstore_acc 16 (by omega) (by omega)]; rfl
  have r10 : GuardedRuns regions image s9 s10 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s9 17 (.base (.ADDI .x5 .x13 0)) (by decide) hpc9 rfl) rfl rfl
  have r11 : GuardedRuns regions image s10 s11 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s10 18 (.base (.ADDI .x10 .x0 0)) (by decide) hpc10 rfl) rfl rfl
  have steps := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo r11
  have halted := steps.halt_success (fetch_of_code image s11 19 (.base .ECALL) (by decide) hpc11 rfl) hs11_x5 hs11_x10 (W - 12)
  dsimp only; rw [show W = (1+1+1+1+1+1+1+1+1+1+1) + (W - 12 + 1) by omega, halted]
  exact ⟨rfl,
    by rw [hs11_mem, hs9_mem, readMem_writeMem, if_neg hdst_02, hs8_mem, hs7_mem, readMem_writeMem, if_neg hdst_01,
      hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, readMem_writeMem, if_pos rfl],
    by rw [hs11_mem, hs9_mem, readMem_writeMem, if_neg hdst_12, hs8_mem, hs7_mem, readMem_writeMem, if_pos rfl],
    by rw [hs11_mem, hs9_mem, readMem_writeMem, if_pos rfl], rfl⟩

private theorem execute_k4 {regions : MemoryRegions} {W : Nat} (s0 : State) (dstBase : Nat)
    (w0 w1 w2 w3 : Word) (enough : 12 ≤ W) (hpc0 : s0.pc = 0x1000)
    (hsrc : s0.getReg .x10 = word DIMENSION_INPUT_BASE) (hdst : s0.getReg .x11 = word dstBase)
    (hkreg : s0.getReg .x12 = 4#64)
    (hload_perm : ∀ off, off + 8 ≤ 136 → off % 8 = 0 →
      regions.permits image (word (DIMENSION_INPUT_BASE + off)).toNat 8 false = true)
    (hstore_perm : ∀ off, off + 8 ≤ 32 → off % 8 = 0 →
      regions.permits image (word (dstBase + off)).toNat 8 true = true)
    (hstore_acc : ∀ off, off + 8 ≤ 32 → off % 8 = 0 → accessValid (word (dstBase + off)) 8 = true)
    (hsep : ∀ o1 o2, o1 < 136 → o2 < 32 → word (DIMENSION_INPUT_BASE + o1) ≠ word (dstBase + o2))
    (hdst_ne : ∀ i j, i < 4 → j < 4 → i ≠ j → word (dstBase + 8 * i) ≠ word (dstBase + 8 * j))
    (hval0 : s0.getMem (word (DIMENSION_INPUT_BASE + 8)) = w0)
    (hval1 : s0.getMem (word (DIMENSION_INPUT_BASE + 40)) = w1)
    (hval2 : s0.getMem (word (DIMENSION_INPUT_BASE + 72)) = w2)
    (hval3 : s0.getMem (word (DIMENSION_INPUT_BASE + 104)) = w3) :
    let result := execute image W s0 (some regions)
    result.exit = .success ∧ result.state.getMem (word dstBase) = w0 ∧
      result.state.getMem (word (dstBase + 8)) = w1 ∧
      result.state.getMem (word (dstBase + 16)) = w2 ∧
      result.state.getMem (word (dstBase + 24)) = w3 ∧ result.cycles = 12 := by
  have off_eq (o : Nat) : s0.getReg .x10 + BitVec.ofNat 64 o = word (DIMENSION_INPUT_BASE + o) := by
    rw [hsrc]; change word DIMENSION_INPUT_BASE + word o = _; rw [← BitVec.ofNat_add]
  have acc_in (o : Nat) (ho : o + 8 ≤ 136) (hal : o % 8 = 0) :
      accessValid (word (DIMENSION_INPUT_BASE + o)) 8 = true :=
    access_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)
  let s1 := execInstrBr s0 (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x6 0)
  let s3 := execInstrBr s2 (.ADDI .x5 .x12 (-3))
  let s4 := execInstrBr s3 (.BGE .x0 .x5 36)
  let s5 := execInstrBr s4 (.LD .x6 .x10 40)
  let s6 := execInstrBr s5 (.SD .x11 .x6 8)
  let s7 := execInstrBr s6 (.LD .x6 .x10 72)
  let s8 := execInstrBr s7 (.SD .x11 .x6 16)
  let s9 := execInstrBr s8 (.LD .x6 .x10 104)
  let s10 := execInstrBr s9 (.SD .x11 .x6 24)
  let s11 := execInstrBr s10 (.ADDI .x10 .x0 0)
  have hpc1 : s1.pc = 0x1004 := by change s0.pc + 4 = _; rw [hpc0]; rfl
  have hpc2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [hpc1]; rfl
  have hpc3 : s3.pc = 0x100c := by change s2.pc + 4 = _; rw [hpc2]; rfl
  have hs1_x10 : s1.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s0.setReg .x6 _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hsrc]
  have hs1_x11 : s1.getReg .x11 = word dstBase := by
    change ((s0.setReg .x6 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hdst]
  have hs1_x6 : s1.getReg .x6 = w0 := by
    change ((s0.setReg .x6 (s0.getMem (s0.getReg .x10 + signExtend12 8))).setPC _).getReg .x6 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), show signExtend12 8 = 8#64 from rfl, off_eq 8, hval0]
  have hs1_x12 : s1.getReg .x12 = 4#64 := by
    change ((s0.setReg .x6 _).setPC _).getReg .x12 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hkreg]
  have hs1_mem (m : Word) : s1.getMem m = s0.getMem m := by
    change ((s0.setReg .x6 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hs2_x10 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s1.setMem _ _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setMem, hs1_x10]
  have hs2_x11 : s2.getReg .x11 = word dstBase := by
    change ((s1.setMem _ _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setMem, hs1_x11]
  have hs2_x12 : s2.getReg .x12 = 4#64 := by
    change ((s1.setMem _ _).setPC _).getReg .x12 = _; rw [getReg_setPC, getReg_setMem, hs1_x12]
  have hs2_mem (m : Word) : s2.getMem m = (s1.setMem (word dstBase) w0).getMem m := by
    change ((s1.setMem (s1.getReg .x11 + signExtend12 0) (s1.getReg .x6)).setPC _).getMem m = _
    rw [getMem_setPC, show signExtend12 0 = 0#64 from rfl, hs1_x11, BitVec.add_zero, hs1_x6]
  have hs3_x5 : s3.getReg .x5 = 1#64 := by
    change ((s2.setReg .x5 (s2.getReg .x12 + signExtend12 (-3))).setPC _).getReg .x5 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), hs2_x12]; rfl
  have hs3_x10 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s2.setReg .x5 _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs2_x10]
  have hs3_x11 : s3.getReg .x11 = word dstBase := by
    change ((s2.setReg .x5 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs2_x11]
  have hs3_mem (m : Word) : s3.getMem m = s2.getMem m := by
    change ((s2.setReg .x5 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hpc4 : s4.pc = 0x1010 := by
    simp [s4, execInstrBr, hs3_x5, MachineState.setPC, hpc3, show s3.getReg .x0 = 0#64 from rfl]
  have hs4_reg (r : Reg) : s4.getReg r = s3.getReg r := by dsimp [s4, execInstrBr]; split <;> simp
  have hs4_mem (m : Word) : s4.getMem m = s3.getMem m := by dsimp [s4, execInstrBr]; split <;> simp
  have hpc5 : s5.pc = 0x1014 := by change s4.pc + 4 = _; rw [hpc4]; rfl
  have hpc6 : s6.pc = 0x1018 := by change s5.pc + 4 = _; rw [hpc5]; rfl
  have hpc7 : s7.pc = 0x101c := by change s6.pc + 4 = _; rw [hpc6]; rfl
  have hpc8 : s8.pc = 0x1020 := by change s7.pc + 4 = _; rw [hpc7]; rfl
  have hpc9 : s9.pc = 0x1024 := by change s8.pc + 4 = _; rw [hpc8]; rfl
  have hpc10 : s10.pc = 0x1028 := by change s9.pc + 4 = _; rw [hpc9]; rfl
  have hpc11 : s11.pc = 0x102c := by change s10.pc + 4 = _; rw [hpc10]; rfl
  have hs4_src40 : s4.getReg .x10 + 40#64 = word (DIMENSION_INPUT_BASE + 40) := by
    rw [hs4_reg .x10, hs3_x10]; change word DIMENSION_INPUT_BASE + word 40 = _; rw [← BitVec.ofNat_add]
  have hs5_x6 : s5.getReg .x6 = w1 := by
    change ((s4.setReg .x6 (s4.getMem (s4.getReg .x10 + signExtend12 40))).setPC _).getReg .x6 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), show signExtend12 40 = 40#64 from rfl,
      hs4_src40, hs4_mem, hs3_mem, hs2_mem, readMem_writeMem,
      if_neg (by simpa only [Nat.add_zero] using hsep 40 0 (by omega) (by omega)), hs1_mem, hval1]
  have hs5_x10 : s5.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s4.setReg .x6 _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs4_reg .x10, hs3_x10]
  have hs5_x11 : s5.getReg .x11 = word dstBase := by
    change ((s4.setReg .x6 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs4_reg .x11, hs3_x11]
  have hs5_x5 : s5.getReg .x5 = 1#64 := by
    change ((s4.setReg .x6 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs4_reg .x5, hs3_x5]
  have hs5_dst8 : s5.getReg .x11 + 8#64 = word (dstBase + 8) := by
    rw [hs5_x11]; change word dstBase + word 8 = _; rw [← BitVec.ofNat_add]
  have hs5_mem (m : Word) : s5.getMem m = s4.getMem m := by
    change ((s4.setReg .x6 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hs6_x10 : s6.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s5.setMem _ _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setMem, hs5_x10]
  have hs6_x11 : s6.getReg .x11 = word dstBase := by
    change ((s5.setMem _ _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setMem, hs5_x11]
  have hs6_x5 : s6.getReg .x5 = 1#64 := by
    change ((s5.setMem _ _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setMem, hs5_x5]
  have hs6_mem (m : Word) : s6.getMem m = (s5.setMem (word (dstBase + 8)) w1).getMem m := by
    change ((s5.setMem (s5.getReg .x11 + signExtend12 8) (s5.getReg .x6)).setPC _).getMem m = _
    rw [getMem_setPC, show signExtend12 8 = 8#64 from rfl, hs5_dst8, hs5_x6]
  have hs6_src72 : s6.getReg .x10 + 72#64 = word (DIMENSION_INPUT_BASE + 72) := by
    rw [hs6_x10]; change word DIMENSION_INPUT_BASE + word 72 = _; rw [← BitVec.ofNat_add]
  have hs7_x6 : s7.getReg .x6 = w2 := by
    change ((s6.setReg .x6 (s6.getMem (s6.getReg .x10 + signExtend12 72))).setPC _).getReg .x6 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), show signExtend12 72 = 72#64 from rfl,
      hs6_src72, hs6_mem, readMem_writeMem, if_neg (hsep 72 8 (by omega) (by omega)),
      hs5_mem, hs4_mem, hs3_mem, hs2_mem, readMem_writeMem,
      if_neg (by simpa only [Nat.add_zero] using hsep 72 0 (by omega) (by omega)), hs1_mem, hval2]
  have hs7_x10 : s7.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s6.setReg .x6 _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs6_x10]
  have hs7_x11 : s7.getReg .x11 = word dstBase := by
    change ((s6.setReg .x6 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs6_x11]
  have hs7_x5 : s7.getReg .x5 = 1#64 := by
    change ((s6.setReg .x6 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs6_x5]
  have hs7_dst16 : s7.getReg .x11 + 16#64 = word (dstBase + 16) := by
    rw [hs7_x11]; change word dstBase + word 16 = _; rw [← BitVec.ofNat_add]
  have hs7_mem (m : Word) : s7.getMem m = s6.getMem m := by
    change ((s6.setReg .x6 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hs8_x10 : s8.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s7.setMem _ _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setMem, hs7_x10]
  have hs8_x11 : s8.getReg .x11 = word dstBase := by
    change ((s7.setMem _ _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setMem, hs7_x11]
  have hs8_x5 : s8.getReg .x5 = 1#64 := by
    change ((s7.setMem _ _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setMem, hs7_x5]
  have hs8_mem (m : Word) : s8.getMem m = (s7.setMem (word (dstBase + 16)) w2).getMem m := by
    change ((s7.setMem (s7.getReg .x11 + signExtend12 16) (s7.getReg .x6)).setPC _).getMem m = _
    rw [getMem_setPC, show signExtend12 16 = 16#64 from rfl, hs7_dst16, hs7_x6]
  have hs8_src104 : s8.getReg .x10 + 104#64 = word (DIMENSION_INPUT_BASE + 104) := by
    rw [hs8_x10]; change word DIMENSION_INPUT_BASE + word 104 = _; rw [← BitVec.ofNat_add]
  have hs9_x6 : s9.getReg .x6 = w3 := by
    change ((s8.setReg .x6 (s8.getMem (s8.getReg .x10 + signExtend12 104))).setPC _).getReg .x6 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), show signExtend12 104 = 104#64 from rfl,
      hs8_src104, hs8_mem, readMem_writeMem, if_neg (hsep 104 16 (by omega) (by omega)),
      hs7_mem, hs6_mem, readMem_writeMem, if_neg (hsep 104 8 (by omega) (by omega)),
      hs5_mem, hs4_mem, hs3_mem, hs2_mem, readMem_writeMem,
      if_neg (by simpa only [Nat.add_zero] using hsep 104 0 (by omega) (by omega)), hs1_mem, hval3]
  have hs9_x11 : s9.getReg .x11 = word dstBase := by
    change ((s8.setReg .x6 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs8_x11]
  have hs9_x5 : s9.getReg .x5 = 1#64 := by
    change ((s8.setReg .x6 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs8_x5]
  have hs9_dst24 : s9.getReg .x11 + 24#64 = word (dstBase + 24) := by
    rw [hs9_x11]; change word dstBase + word 24 = _; rw [← BitVec.ofNat_add]
  have hs9_mem (m : Word) : s9.getMem m = s8.getMem m := by
    change ((s8.setReg .x6 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hs10_x5 : s10.getReg .x5 = 1#64 := by
    change ((s9.setMem _ _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setMem, hs9_x5]
  have hs10_mem (m : Word) : s10.getMem m = (s9.setMem (word (dstBase + 24)) w3).getMem m := by
    change ((s9.setMem (s9.getReg .x11 + signExtend12 24) (s9.getReg .x6)).setPC _).getMem m = _
    rw [getMem_setPC, show signExtend12 24 = 24#64 from rfl, hs9_dst24, hs9_x6]
  have hs11_x5 : s11.getReg .x5 = 1#64 := by
    change ((s10.setReg .x10 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs10_x5]
  have hs11_x10 : s11.getReg .x10 = 0#64 := by
    change ((s10.setReg .x10 (0#64 + signExtend12 0)).setPC _).getReg .x10 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide)]; rfl
  have hs11_mem (m : Word) : s11.getMem m = s10.getMem m := by
    change ((s10.setReg .x10 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have r1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 0 (.base (.LD .x6 .x10 8)) (by decide) hpc0 rfl)
    · change regions.permits image (s0.getReg .x10 + 8#64).toNat 8 false = true; rw [off_eq 8]; exact hload_perm 8 (by omega) (by omega)
    change (if accessValid (s0.getReg .x10 + 8#64) 8 then some s1 else none) = _; rw [off_eq 8, acc_in 8 (by omega) (by omega)]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.SD .x11 .x6 0)) (by decide) hpc1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [hs1_x11, BitVec.add_zero]; simpa only [Nat.add_zero] using hstore_perm 0 (by omega) (by omega)
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [hs1_x11, BitVec.add_zero]
    have ha0 : accessValid (word dstBase) 8 = true := by simpa only [Nat.add_zero] using hstore_acc 0 (by omega) (by omega)
    rw [ha0]; rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.ADDI .x5 .x12 (-3))) (by decide) hpc2 rfl) rfl rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.BGE .x0 .x5 36)) (by decide) hpc3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 s5 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 4 (.base (.LD .x6 .x10 40)) (by decide) hpc4 rfl)
    · change regions.permits image (s4.getReg .x10 + 40#64).toNat 8 false = true; rw [hs4_src40]; exact hload_perm 40 (by omega) (by omega)
    change (if accessValid (s4.getReg .x10 + 40#64) 8 then some s5 else none) = _; rw [hs4_src40, acc_in 40 (by omega) (by omega)]; rfl
  have r6 : GuardedRuns regions image s5 s6 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s5 5 (.base (.SD .x11 .x6 8)) (by decide) hpc5 rfl)
    · change regions.permits image (s5.getReg .x11 + 8#64).toNat 8 true = true; rw [hs5_dst8]; exact hstore_perm 8 (by omega) (by omega)
    change (if accessValid (s5.getReg .x11 + 8#64) 8 then some s6 else none) = _; rw [hs5_dst8, hstore_acc 8 (by omega) (by omega)]; rfl
  have r7 : GuardedRuns regions image s6 s7 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s6 6 (.base (.LD .x6 .x10 72)) (by decide) hpc6 rfl)
    · change regions.permits image (s6.getReg .x10 + 72#64).toNat 8 false = true; rw [hs6_src72]; exact hload_perm 72 (by omega) (by omega)
    change (if accessValid (s6.getReg .x10 + 72#64) 8 then some s7 else none) = _; rw [hs6_src72, acc_in 72 (by omega) (by omega)]; rfl
  have r8 : GuardedRuns regions image s7 s8 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s7 7 (.base (.SD .x11 .x6 16)) (by decide) hpc7 rfl)
    · change regions.permits image (s7.getReg .x11 + 16#64).toNat 8 true = true; rw [hs7_dst16]; exact hstore_perm 16 (by omega) (by omega)
    change (if accessValid (s7.getReg .x11 + 16#64) 8 then some s8 else none) = _; rw [hs7_dst16, hstore_acc 16 (by omega) (by omega)]; rfl
  have r9 : GuardedRuns regions image s8 s9 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s8 8 (.base (.LD .x6 .x10 104)) (by decide) hpc8 rfl)
    · change regions.permits image (s8.getReg .x10 + 104#64).toNat 8 false = true; rw [hs8_src104]; exact hload_perm 104 (by omega) (by omega)
    change (if accessValid (s8.getReg .x10 + 104#64) 8 then some s9 else none) = _; rw [hs8_src104, acc_in 104 (by omega) (by omega)]; rfl
  have r10 : GuardedRuns regions image s9 s10 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s9 9 (.base (.SD .x11 .x6 24)) (by decide) hpc9 rfl)
    · change regions.permits image (s9.getReg .x11 + 24#64).toNat 8 true = true; rw [hs9_dst24]; exact hstore_perm 24 (by omega) (by omega)
    change (if accessValid (s9.getReg .x11 + 24#64) 8 then some s10 else none) = _; rw [hs9_dst24, hstore_acc 24 (by omega) (by omega)]; rfl
  have r11 : GuardedRuns regions image s10 s11 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s10 10 (.base (.ADDI .x10 .x0 0)) (by decide) hpc10 rfl) rfl rfl
  have steps := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo r11
  have halted := steps.halt_success (fetch_of_code image s11 11 (.base .ECALL) (by decide) hpc11 rfl) hs11_x5 hs11_x10 (W - 12)
  dsimp only; rw [show W = (1+1+1+1+1+1+1+1+1+1+1) + (W - 12 + 1) by omega, halted]
  exact ⟨rfl,
    by rw [hs11_mem, hs10_mem, readMem_writeMem, if_neg (by simpa only [Nat.mul_zero, Nat.add_zero] using hdst_ne 0 3 (by decide) (by decide) (by decide)),
      hs9_mem, hs8_mem, readMem_writeMem, if_neg (by simpa only [Nat.mul_zero, Nat.add_zero] using hdst_ne 0 2 (by decide) (by decide) (by decide)),
      hs7_mem, hs6_mem, readMem_writeMem, if_neg (by simpa only [Nat.mul_zero, Nat.add_zero] using hdst_ne 0 1 (by decide) (by decide) (by decide)),
      hs5_mem, hs4_mem, hs3_mem, hs2_mem, readMem_writeMem, if_pos rfl],
    by rw [hs11_mem, hs10_mem, readMem_writeMem, if_neg (hdst_ne 1 3 (by decide) (by decide) (by decide)),
      hs9_mem, hs8_mem, readMem_writeMem, if_neg (hdst_ne 1 2 (by decide) (by decide) (by decide)),
      hs7_mem, hs6_mem, readMem_writeMem, if_pos rfl],
    by rw [hs11_mem, hs10_mem, readMem_writeMem, if_neg (hdst_ne 2 3 (by decide) (by decide) (by decide)),
      hs9_mem, hs8_mem, readMem_writeMem, if_pos rfl],
    by rw [hs11_mem, hs10_mem, readMem_writeMem, if_pos rfl], rfl⟩

private theorem run_k1 {p S W : Nat} (basis : Basis 1) (hp : 1 ≤ p) (hp4 : p ≤ 4)
    (enough : 12 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S gN gD)
      (some (dimensionRegions p 1 image S gN gD))
    result.exit = .success ∧
      HermiteShortVector gN gD basis (riscvDimensionOutput p 1 gN gD result.state) ∧
      result.cycles ≤ W := by
  have iw := input_limbs_le4 hp4
  have ow := output_limbs_le4 hp4
  have dst0 : riscvDimensionOutputBase p 1 = DIMENSION_INPUT_BASE + 16 := by
    simp [riscvDimensionOutputBase, inputBytes, iw]
  have hload_perm := permits_input (p := p) (k := 1) (S := S) (offset := 8) hp hp4 (by simp [inputBytes, iw])
  have hstore_perm : (dimensionRegions p 1 image S gN gD).permits image
      (word (riscvDimensionOutputBase p 1)).toNat 8 true = true := by
    simpa only [Nat.add_zero] using permits_output (p := p) (k := 1) (S := S) (offset := 0) hp hp4 (by simp [outputBytes, ow])
  have hstore_acc : accessValid (word (riscvDimensionOutputBase p 1)) 8 = true := by
    rw [dst0]; exact access_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)
  have hx13 : (riscvDimensionInitial p image basis S gN gD).getReg .x13 = 1#64 := by
    change BitVec.ofNat 64 (inputLimbs p) = 1#64; rw [iw]
  obtain ⟨hexit, hmem, hcyc⟩ := execute_k1
    (regions := dimensionRegions p 1 image S gN gD)
    (riscvDimensionInitial p image basis S gN gD)
    (riscvDimensionOutputBase p 1) (BitVec.ofInt 64 (basis 0 0)) (Nat.le_trans (by decide : 9 ≤ 12) enough)
    rfl rfl rfl rfl hx13 hload_perm hstore_perm hstore_acc
    (by simpa using initial_entry (p := p) (k := 1) (S := S) basis hp hp4 0 0)
  refine ⟨hexit, ?_, by omega⟩
  have hout : riscvDimensionOutput p 1 gN gD
      (execute image W (riscvDimensionInitial p image basis S gN gD)
        (some (dimensionRegions p 1 image S gN gD))).state = fun i : Fin 1 => basis i ⟨0, by decide⟩ := by
    funext i; fin_cases i
    simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
    rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 1) = word (riscvDimensionOutputBase p 1) from rfl, hmem]
    have hb := input.2 0 0; rw [entry_bits_le4 (by omega) hp4] at hb
    exact int_toInt_ofInt_17 hb
  rw [hout]; exact short_col0_le3 basis p (by decide) (by decide) hp hp4 input

private theorem run_k2 {p S W : Nat} (basis : Basis 2) (hp : 2 ≤ p) (hp4 : p ≤ 4)
    (enough : 12 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S gN gD)
      (some (dimensionRegions p 2 image S gN gD))
    result.exit = .success ∧
      HermiteShortVector gN gD basis (riscvDimensionOutput p 2 gN gD result.state) ∧
      result.cycles ≤ W := by
  have iw := input_limbs_le4 hp4
  have ow := output_limbs_le4 hp4
  have entries := input.2; rw [entry_bits_le4 (by omega) hp4] at entries
  have dstBase : riscvDimensionOutputBase p 2 = DIMENSION_INPUT_BASE + 40 := by
    simp [riscvDimensionOutputBase, inputBytes, iw]
  have hdst_ne : word (riscvDimensionOutputBase p 2) ≠ word (riscvDimensionOutputBase p 2 + 8) := by
    intro eq; have := congrArg BitVec.toNat eq; rw [dstBase] at this
    simp only [word, BitVec.toNat_ofNat] at this; unfold DIMENSION_INPUT_BASE at this; omega
  have hne_in_out : word (DIMENSION_INPUT_BASE + 24) ≠ word (riscvDimensionOutputBase p 2) := by
    intro eq; have := congrArg BitVec.toNat eq; rw [dstBase] at this
    simp only [word, BitVec.toNat_ofNat] at this; unfold DIMENSION_INPUT_BASE at this; omega
  have hload_perm (off : Nat) (ho : off + 8 ≤ 40) (_ : off % 8 = 0) :=
    permits_input (p := p) (k := 2) (S := S) (offset := off) hp hp4 (by simp [inputBytes, iw]; omega)
  have hstore_perm (off : Nat) (ho : off + 8 ≤ 16) (_ : off % 8 = 0) :=
    permits_output (p := p) (k := 2) (S := S) (offset := off) hp hp4 (by simp [outputBytes, ow]; omega)
  have hstore_acc (off : Nat) (ho : off + 8 ≤ 16) (hal : off % 8 = 0) :
      accessValid (word (riscvDimensionOutputBase p 2 + off)) 8 = true := by
    rw [dstBase]; exact access_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)
  have hx13 : (riscvDimensionInitial p image basis S gN gD).getReg .x13 = 1#64 := by
    change BitVec.ofNat 64 (inputLimbs p) = 1#64; rw [iw]
  obtain ⟨hexit, hm0, hm1, hcyc⟩ := execute_k2
    (regions := dimensionRegions p 2 image S gN gD)
    (riscvDimensionInitial p image basis S gN gD)
    (riscvDimensionOutputBase p 2)
    (BitVec.ofInt 64 (basis 0 0)) (BitVec.ofInt 64 (basis 1 0)) (Nat.le_trans (by decide : 11 ≤ 12) enough)
    rfl rfl rfl rfl hx13 hload_perm hstore_perm hstore_acc hdst_ne hne_in_out
    (by simpa using initial_entry (p := p) (k := 2) (S := S) basis hp hp4 0 0)
    (by simpa using initial_entry (p := p) (k := 2) (S := S) basis hp hp4 1 0)
  refine ⟨hexit, ?_, by omega⟩
  have hout : riscvDimensionOutput p 2 gN gD
      (execute image W (riscvDimensionInitial p image basis S gN gD)
        (some (dimensionRegions p 2 image S gN gD))).state = fun i : Fin 2 => basis i ⟨0, by decide⟩ := by
    funext i; fin_cases i
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 2) = word (riscvDimensionOutputBase p 2) from rfl, hm0]
      exact int_toInt_ofInt_17 (entries 0 0)
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero]
      rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 2 + 8) = word (riscvDimensionOutputBase p 2 + 8) from rfl, hm1]
      exact int_toInt_ofInt_17 (entries 1 0)
  rw [hout]; exact short_col0_le3 basis p (by decide) (by decide) hp hp4 input

private theorem run_k3 {p S W : Nat} (basis : Basis 3) (hp : 3 ≤ p) (hp4 : p ≤ 4)
    (enough : 12 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S gN gD)
      (some (dimensionRegions p 3 image S gN gD))
    result.exit = .success ∧
      HermiteShortVector gN gD basis (riscvDimensionOutput p 3 gN gD result.state) ∧
      result.cycles ≤ W := by
  have iw := input_limbs_le4 hp4
  have ow := output_limbs_le4 hp4
  have entries := input.2; rw [entry_bits_le4 (by omega) hp4] at entries
  have dstBase : riscvDimensionOutputBase p 3 = DIMENSION_INPUT_BASE + 80 := by
    simp [riscvDimensionOutputBase, inputBytes, iw]
  have hsep (o1 o2 : Nat) (h1 : o1 < 80) (h2 : o2 < 24) :
      word (DIMENSION_INPUT_BASE + o1) ≠ word (riscvDimensionOutputBase p 3 + o2) := by
    intro eq; have := congrArg BitVec.toNat eq; rw [dstBase] at this
    simp only [word, BitVec.toNat_ofNat] at this; unfold DIMENSION_INPUT_BASE at this; omega
  have hdst_01 : word (riscvDimensionOutputBase p 3) ≠ word (riscvDimensionOutputBase p 3 + 8) := by
    intro eq; have := congrArg BitVec.toNat eq; rw [dstBase] at this
    simp only [word, BitVec.toNat_ofNat] at this; unfold DIMENSION_INPUT_BASE at this; omega
  have hdst_02 : word (riscvDimensionOutputBase p 3) ≠ word (riscvDimensionOutputBase p 3 + 16) := by
    intro eq; have := congrArg BitVec.toNat eq; rw [dstBase] at this
    simp only [word, BitVec.toNat_ofNat] at this; unfold DIMENSION_INPUT_BASE at this; omega
  have hdst_12 : word (riscvDimensionOutputBase p 3 + 8) ≠ word (riscvDimensionOutputBase p 3 + 16) := by
    intro eq; have := congrArg BitVec.toNat eq; rw [dstBase] at this
    simp only [word, BitVec.toNat_ofNat] at this; unfold DIMENSION_INPUT_BASE at this; omega
  have hload_perm (off : Nat) (ho : off + 8 ≤ 80) (_ : off % 8 = 0) :=
    permits_input (p := p) (k := 3) (S := S) (offset := off) hp hp4 (by simp [inputBytes, iw]; omega)
  have hstore_perm (off : Nat) (ho : off + 8 ≤ 24) (_ : off % 8 = 0) :=
    permits_output (p := p) (k := 3) (S := S) (offset := off) hp hp4 (by simp [outputBytes, ow]; omega)
  have hstore_acc (off : Nat) (ho : off + 8 ≤ 24) (hal : off % 8 = 0) :
      accessValid (word (riscvDimensionOutputBase p 3 + off)) 8 = true := by
    rw [dstBase]; exact access_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)
  have hx13 : (riscvDimensionInitial p image basis S gN gD).getReg .x13 = 1#64 := by
    change BitVec.ofNat 64 (inputLimbs p) = 1#64; rw [iw]
  obtain ⟨hexit, hm0, hm1, hm2, hcyc⟩ := execute_k3
    (regions := dimensionRegions p 3 image S gN gD)
    (riscvDimensionInitial p image basis S gN gD)
    (riscvDimensionOutputBase p 3)
    (BitVec.ofInt 64 (basis 0 0)) (BitVec.ofInt 64 (basis 1 0)) (BitVec.ofInt 64 (basis 2 0))
    enough rfl rfl rfl rfl hx13 hload_perm hstore_perm hstore_acc hsep hdst_01 hdst_02 hdst_12
    (by simpa using initial_entry (p := p) (k := 3) (S := S) basis hp hp4 0 0)
    (by simpa using initial_entry (p := p) (k := 3) (S := S) basis hp hp4 1 0)
    (by simpa using initial_entry (p := p) (k := 3) (S := S) basis hp hp4 2 0)
  refine ⟨hexit, ?_, by omega⟩
  have hout : riscvDimensionOutput p 3 gN gD
      (execute image W (riscvDimensionInitial p image basis S gN gD)
        (some (dimensionRegions p 3 image S gN gD))).state = fun i : Fin 3 => basis i ⟨0, by decide⟩ := by
    funext i; fin_cases i
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 3) = word (riscvDimensionOutputBase p 3) from rfl, hm0]
      exact int_toInt_ofInt_17 (entries 0 0)
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero]
      rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 3 + 8) = word (riscvDimensionOutputBase p 3 + 8) from rfl, hm1]
      exact int_toInt_ofInt_17 (entries 1 0)
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero]
      rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 3 + 16) = word (riscvDimensionOutputBase p 3 + 16) from rfl, hm2]
      exact int_toInt_ofInt_17 (entries 2 0)
  rw [hout]; exact short_col0_le3 basis p (by decide) (by decide) hp hp4 input

private theorem run_k4 {p S W : Nat} (basis : Basis 4) (hp : 4 ≤ p) (hp4 : p ≤ 4)
    (enough : 12 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S gN gD)
      (some (dimensionRegions p 4 image S gN gD))
    result.exit = .success ∧
      HermiteShortVector gN gD basis (riscvDimensionOutput p 4 gN gD result.state) ∧
      result.cycles ≤ W := by
  have iw := input_limbs_le4 hp4
  have ow := output_limbs_le4 hp4
  have entries := input.2; rw [entry_bits_le4 (by omega) hp4] at entries
  have dstBase : riscvDimensionOutputBase p 4 = DIMENSION_INPUT_BASE + 136 := by
    simp [riscvDimensionOutputBase, inputBytes, iw]
  have hsep (o1 o2 : Nat) (h1 : o1 < 136) (h2 : o2 < 32) :
      word (DIMENSION_INPUT_BASE + o1) ≠ word (riscvDimensionOutputBase p 4 + o2) := by
    intro eq; have := congrArg BitVec.toNat eq; rw [dstBase] at this
    simp only [word, BitVec.toNat_ofNat] at this; unfold DIMENSION_INPUT_BASE at this; omega
  have hdst_ne (i j : Nat) (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
      word (riscvDimensionOutputBase p 4 + 8 * i) ≠ word (riscvDimensionOutputBase p 4 + 8 * j) := by
    intro eq; have := congrArg BitVec.toNat eq; rw [dstBase] at this
    simp only [word, BitVec.toNat_ofNat] at this; unfold DIMENSION_INPUT_BASE at this; omega
  have hload_perm (off : Nat) (ho : off + 8 ≤ 136) (_ : off % 8 = 0) :=
    permits_input (p := p) (k := 4) (S := S) (offset := off) hp hp4 (by simp [inputBytes, iw]; omega)
  have hstore_perm (off : Nat) (ho : off + 8 ≤ 32) (_ : off % 8 = 0) :=
    permits_output (p := p) (k := 4) (S := S) (offset := off) hp hp4 (by simp [outputBytes, ow]; omega)
  have hstore_acc (off : Nat) (ho : off + 8 ≤ 32) (hal : off % 8 = 0) :
      accessValid (word (riscvDimensionOutputBase p 4 + off)) 8 = true := by
    rw [dstBase]; exact access_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)
  obtain ⟨hexit, hm0, hm1, hm2, hm3, hcyc⟩ := execute_k4
    (regions := dimensionRegions p 4 image S gN gD)
    (riscvDimensionInitial p image basis S gN gD)
    (riscvDimensionOutputBase p 4)
    (BitVec.ofInt 64 (basis 0 0)) (BitVec.ofInt 64 (basis 1 0))
    (BitVec.ofInt 64 (basis 2 0)) (BitVec.ofInt 64 (basis 3 0))
    enough rfl rfl rfl rfl hload_perm hstore_perm hstore_acc hsep hdst_ne
    (by simpa using initial_entry (p := p) (k := 4) (S := S) basis hp hp4 0 0)
    (by simpa using initial_entry (p := p) (k := 4) (S := S) basis hp hp4 1 0)
    (by simpa using initial_entry (p := p) (k := 4) (S := S) basis hp hp4 2 0)
    (by simpa using initial_entry (p := p) (k := 4) (S := S) basis hp hp4 3 0)
  refine ⟨hexit, ?_, by omega⟩
  have hout : riscvDimensionOutput p 4 gN gD
      (execute image W (riscvDimensionInitial p image basis S gN gD)
        (some (dimensionRegions p 4 image S gN gD))).state = fun i : Fin 4 => basis i 0 := by
    funext i; fin_cases i
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 4) = word (riscvDimensionOutputBase p 4) from rfl, hm0]
      exact int_toInt_ofInt_17 (entries 0 0)
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero]
      rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 4 + 8) = word (riscvDimensionOutputBase p 4 + 8) from rfl, hm1]
      exact int_toInt_ofInt_17 (entries 1 0)
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero]
      rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 4 + 16) = word (riscvDimensionOutputBase p 4 + 16) from rfl, hm2]
      exact int_toInt_ofInt_17 (entries 2 0)
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero]
      rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 4 + 24) = word (riscvDimensionOutputBase p 4 + 24) from rfl, hm3]
      exact int_toInt_ofInt_17 (entries 3 0)
  rw [hout]; exact short_col0_4 basis p hp hp4 input

theorem run {p k S W : Nat} (basis : Basis k) (hk0 : 0 < k) (hkp : k ≤ p) (hp4 : p ≤ 4)
    (enough : 12 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S gN gD)
      (some (dimensionRegions p k image S gN gD))
    result.exit = .success ∧
      HermiteShortVector gN gD basis (riscvDimensionOutput p k gN gD result.state) ∧
      result.cycles ≤ W := by
  have hk4 : k ≤ 4 := by omega
  interval_cases k
  · exact run_k1 basis hkp hp4 enough input
  · exact run_k2 basis hkp hp4 enough input
  · exact run_k3 basis hkp hp4 enough input
  · exact run_k4 basis hkp hp4 enough input

end HermiteSVP.Dim4Fast
