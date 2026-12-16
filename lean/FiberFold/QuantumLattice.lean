namespace FiberFold

def TOTAL_QNEURONS : Nat := 50000

structure Slice where
  name : String
  base : Nat
  count : Nat
deriving DecidableEq, Repr

def Slice.stop (s : Slice) : Nat := s.base + s.count

def hydration : Slice := { name := "HYDRATION", base := 0, count := 42000 }

def mito : Slice := { name := "MITO", base := 42000, count := 2000 }

def ribo : Slice := { name := "RIBO", base := 44000, count := 1000 }

def prot : Slice := { name := "PROT", base := 45000, count := 1000 }

def protein : Slice := { name := "PROTEIN", base := 46000, count := 2500 }

def chaperone : Slice := { name := "CHAPERONE", base := 48500, count := 1500 }

def slices : List Slice := [hydration, mito, ribo, prot, protein, chaperone]

theorem slice_counts_sum : (slices.map Slice.count).sum = TOTAL_QNEURONS := by
  decide

def Slice.Disjoint (a b : Slice) : Prop := a.stop ≤ b.base ∨ b.stop ≤ a.base

instance : DecidableRel Slice.Disjoint := fun a b =>
  inferInstanceAs (Decidable (a.stop ≤ b.base ∨ b.stop ≤ a.base))

theorem slices_pairwise_disjoint : slices.Pairwise Slice.Disjoint := by
  decide

def sliceAt (i : Nat) : Slice :=
  if i < 42000 then hydration
  else if i < 44000 then mito
  else if i < 45000 then ribo
  else if i < 46000 then prot
  else if i < 48500 then protein
  else chaperone

theorem sliceAt_mem (i : Nat) : sliceAt i ∈ slices := by
  unfold sliceAt
  split
  · simp [slices]
  split
  · simp [slices]
  split
  · simp [slices]
  split
  · simp [slices]
  split
  · simp [slices]
  · simp [slices]

theorem sliceAt_contains (i : Nat) (h : i < TOTAL_QNEURONS) :
    (sliceAt i).base ≤ i ∧ i < (sliceAt i).stop := by
  unfold sliceAt TOTAL_QNEURONS at *
  split
  · simp [hydration, Slice.stop]; omega
  split
  · simp [mito, Slice.stop]; omega
  split
  · simp [ribo, Slice.stop]; omega
  split
  · simp [prot, Slice.stop]; omega
  split
  · simp [protein, Slice.stop]; omega
  · simp [chaperone, Slice.stop]; omega

theorem slices_cover (i : Nat) (h : i < TOTAL_QNEURONS) :
    ∃ s ∈ slices, s.base ≤ i ∧ i < s.stop :=
  ⟨sliceAt i, sliceAt_mem i, sliceAt_contains i h⟩

def PROTECTED_BASE : Nat := 46000
def PROTECTED_COUNT : Nat := 320
def PROTECTED_STOP : Nat := PROTECTED_BASE + PROTECTED_COUNT

def FORCE_FIBER_BASE : Nat := 46000
def FORCE_FIBER_COUNT : Nat := 48

def CONTACT_FIBER_BASE : Nat := 46128
def CONTACT_FIBER_COUNT : Nat := 160

theorem force_fiber_inside_protected :
    PROTECTED_BASE ≤ FORCE_FIBER_BASE ∧
      FORCE_FIBER_BASE + FORCE_FIBER_COUNT ≤ PROTECTED_STOP := by
  decide

theorem contact_fiber_inside_protected :
    PROTECTED_BASE ≤ CONTACT_FIBER_BASE ∧
      CONTACT_FIBER_BASE + CONTACT_FIBER_COUNT ≤ PROTECTED_STOP := by
  decide

def setW0 (ampX ampY : BitVec 8) (phaseAmp : BitVec 16) : BitVec 32 :=
  ampX.setWidth 32 ||| (ampY.setWidth 32) <<< 8 ||| (phaseAmp.setWidth 32) <<< 16

def setW1 (conf : BitVec 10) (tunnelAcc : BitVec 5) (flags : BitVec 3)
    (bias : BitVec 4) (fw0 fw1 : BitVec 3) (wormholeDir : BitVec 4) : BitVec 32 :=
  conf.setWidth 32 ||| (tunnelAcc.setWidth 32) <<< 10 ||| (flags.setWidth 32) <<< 15
    ||| (bias.setWidth 32) <<< 18 ||| (fw0.setWidth 32) <<< 22
    ||| (fw1.setWidth 32) <<< 25 ||| (wormholeDir.setWidth 32) <<< 28

def getAmpX (w : BitVec 32) : BitVec 8 := w.truncate 8
def getAmpY (w : BitVec 32) : BitVec 8 := (w >>> 8).truncate 8
def getPhaseAmp (w : BitVec 32) : BitVec 16 := (w >>> 16).truncate 16
def getConf (w : BitVec 32) : BitVec 10 := w.truncate 10
def getTunnelAcc (w : BitVec 32) : BitVec 5 := (w >>> 10).truncate 5
def getFlags (w : BitVec 32) : BitVec 3 := (w >>> 15).truncate 3
def getBias (w : BitVec 32) : BitVec 4 := (w >>> 18).truncate 4
def getFw0 (w : BitVec 32) : BitVec 3 := (w >>> 22).truncate 3
def getFw1 (w : BitVec 32) : BitVec 3 := (w >>> 25).truncate 3
def getWormholeDir (w : BitVec 32) : BitVec 4 := (w >>> 28).truncate 4

theorem getAmpX_setW0 (x y : BitVec 8) (p : BitVec 16) :
    getAmpX (setW0 x y p) = x := by
  ext i hi
  simp [getAmpX, setW0]

theorem getAmpY_setW0 (x y : BitVec 8) (p : BitVec 16) :
    getAmpY (setW0 x y p) = y := by
  ext i hi
  have h1 : 8 + i < 32 := by omega
  have h2 : i < 8 := hi
  have h3 : 8 + i < 16 := by omega
  have h5 : ¬ (8 + i < 8) := by omega
  simp [getAmpY, setW0, h1, h2, h3, h5]

theorem getPhaseAmp_setW0 (x y : BitVec 8) (p : BitVec 16) :
    getPhaseAmp (setW0 x y p) = p := by
  ext i hi
  have h1 : 16 + i < 32 := by omega
  have h2 : i < 16 := hi
  have h3 : x.getLsbD (16 + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have h4 : y.getLsbD (16 + i - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have h5 : ¬ (16 + i < 16) := by omega
  simp [getPhaseAmp, setW0, h1, h2, h3, h4, h5]

theorem getConf_setW1 (c : BitVec 10) (t : BitVec 5) (fl : BitVec 3)
    (b : BitVec 4) (f0 f1 : BitVec 3) (wd : BitVec 4) :
    getConf (setW1 c t fl b f0 f1 wd) = c := by
  ext i hi
  simp [getConf, setW1]

theorem getTunnelAcc_setW1 (c : BitVec 10) (t : BitVec 5) (fl : BitVec 3)
    (b : BitVec 4) (f0 f1 : BitVec 3) (wd : BitVec 4) :
    getTunnelAcc (setW1 c t fl b f0 f1 wd) = t := by
  ext i hi
  have h32 : 10 + i < 32 := by omega
  have h5 : i < 5 := hi
  have hn10 : ¬ (10 + i < 10) := by omega
  have h15 : 10 + i < 15 := by omega
  have h18 : 10 + i < 18 := by omega
  have h22 : 10 + i < 22 := by omega
  have h25 : 10 + i < 25 := by omega
  have h28 : 10 + i < 28 := by omega
  simp [getTunnelAcc, setW1, h32, h5, hn10, h15, h18, h22, h25, h28]

theorem getFlags_setW1 (c : BitVec 10) (t : BitVec 5) (fl : BitVec 3)
    (b : BitVec 4) (f0 f1 : BitVec 3) (wd : BitVec 4) :
    getFlags (setW1 c t fl b f0 f1 wd) = fl := by
  ext i hi
  have h32 : 15 + i < 32 := by omega
  have h3 : i < 3 := hi
  have hc : c.getLsbD (15 + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have ht : t.getLsbD (15 + i - 10) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have hn15 : ¬ (15 + i < 15) := by omega
  have h18 : 15 + i < 18 := by omega
  have h22 : 15 + i < 22 := by omega
  have h25 : 15 + i < 25 := by omega
  have h28 : 15 + i < 28 := by omega
  simp [getFlags, setW1, h32, h3, hc, ht, hn15, h18, h22, h25, h28]

theorem getBias_setW1 (c : BitVec 10) (t : BitVec 5) (fl : BitVec 3)
    (b : BitVec 4) (f0 f1 : BitVec 3) (wd : BitVec 4) :
    getBias (setW1 c t fl b f0 f1 wd) = b := by
  ext i hi
  have h32 : 18 + i < 32 := by omega
  have h4 : i < 4 := hi
  have hc : c.getLsbD (18 + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have ht : t.getLsbD (18 + i - 10) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have hfl : fl.getLsbD (18 + i - 15) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have hn18 : ¬ (18 + i < 18) := by omega
  have h22 : 18 + i < 22 := by omega
  have h25 : 18 + i < 25 := by omega
  have h28 : 18 + i < 28 := by omega
  simp [getBias, setW1, h32, h4, hc, ht, hfl, hn18, h22, h25, h28]

theorem getFw0_setW1 (c : BitVec 10) (t : BitVec 5) (fl : BitVec 3)
    (b : BitVec 4) (f0 f1 : BitVec 3) (wd : BitVec 4) :
    getFw0 (setW1 c t fl b f0 f1 wd) = f0 := by
  ext i hi
  have h32 : 22 + i < 32 := by omega
  have h3 : i < 3 := hi
  have hc : c.getLsbD (22 + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have ht : t.getLsbD (22 + i - 10) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have hfl : fl.getLsbD (22 + i - 15) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have hb : b.getLsbD (22 + i - 18) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have hn22 : ¬ (22 + i < 22) := by omega
  have h25 : 22 + i < 25 := by omega
  have h28 : 22 + i < 28 := by omega
  simp [getFw0, setW1, h32, h3, hc, ht, hfl, hb, hn22, h25, h28]

theorem getFw1_setW1 (c : BitVec 10) (t : BitVec 5) (fl : BitVec 3)
    (b : BitVec 4) (f0 f1 : BitVec 3) (wd : BitVec 4) :
    getFw1 (setW1 c t fl b f0 f1 wd) = f1 := by
  ext i hi
  have h32 : 25 + i < 32 := by omega
  have h3 : i < 3 := hi
  have hc : c.getLsbD (25 + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have ht : t.getLsbD (25 + i - 10) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have hfl : fl.getLsbD (25 + i - 15) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have hb : b.getLsbD (25 + i - 18) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have hf0 : f0.getLsbD (25 + i - 22) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have hn25 : ¬ (25 + i < 25) := by omega
  have h28 : 25 + i < 28 := by omega
  simp [getFw1, setW1, h32, h3, hc, ht, hfl, hb, hf0, hn25, h28]

theorem getWormholeDir_setW1 (c : BitVec 10) (t : BitVec 5) (fl : BitVec 3)
    (b : BitVec 4) (f0 f1 : BitVec 3) (wd : BitVec 4) :
    getWormholeDir (setW1 c t fl b f0 f1 wd) = wd := by
  ext i hi
  have h32 : 28 + i < 32 := by omega
  have h4 : i < 4 := hi
  have hc : c.getLsbD (28 + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have ht : t.getLsbD (28 + i - 10) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have hfl : fl.getLsbD (28 + i - 15) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have hb : b.getLsbD (28 + i - 18) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have hf0 : f0.getLsbD (28 + i - 22) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have hf1 : f1.getLsbD (28 + i - 25) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have hn28 : ¬ (28 + i < 28) := by omega
  simp [getWormholeDir, setW1, h32, h4, hc, ht, hfl, hb, hf0, hf1, hn28]

def enc8 (v : Int) : BitVec 8 := BitVec.ofInt 8 v
def dec8 (b : BitVec 8) : Int := b.toInt
def enc16 (v : Int) : BitVec 16 := BitVec.ofInt 16 v
def dec16 (b : BitVec 16) : Int := b.toInt
def enc4 (v : Int) : BitVec 4 := BitVec.ofInt 4 v
def dec4 (b : BitVec 4) : Int := b.toInt
def enc3 (v : Int) : BitVec 3 := BitVec.ofInt 3 v
def dec3 (b : BitVec 3) : Int := b.toInt
def enc10 (v : Nat) : BitVec 10 := BitVec.ofNat 10 v
def dec10 (b : BitVec 10) : Nat := b.toNat
def enc5 (v : Nat) : BitVec 5 := BitVec.ofNat 5 v
def dec5 (b : BitVec 5) : Nat := b.toNat
def enc3u (v : Nat) : BitVec 3 := BitVec.ofNat 3 v
def dec3u (b : BitVec 3) : Nat := b.toNat
def enc4u (v : Nat) : BitVec 4 := BitVec.ofNat 4 v
def dec4u (b : BitVec 4) : Nat := b.toNat

theorem dec8_enc8 {v : Int} (h1 : -128 ≤ v) (h2 : v < 128) : dec8 (enc8 v) = v := by
  unfold dec8 enc8
  rw [BitVec.toInt_ofInt]
  show v.bmod 256 = v
  apply Int.bmod_eq_of_le
  · have : ((256 : Nat) : Int) / 2 = 128 := by decide
    omega
  · have : (((256 : Nat) : Int) + 1) / 2 = 128 := by decide
    omega

theorem dec16_enc16 {v : Int} (h1 : -32768 ≤ v) (h2 : v < 32768) : dec16 (enc16 v) = v := by
  unfold dec16 enc16
  rw [BitVec.toInt_ofInt]
  show v.bmod 65536 = v
  apply Int.bmod_eq_of_le
  · have : ((65536 : Nat) : Int) / 2 = 32768 := by decide
    omega
  · have : (((65536 : Nat) : Int) + 1) / 2 = 32768 := by decide
    omega

theorem dec4_enc4 {v : Int} (h1 : -8 ≤ v) (h2 : v < 8) : dec4 (enc4 v) = v := by
  unfold dec4 enc4
  rw [BitVec.toInt_ofInt]
  show v.bmod 16 = v
  apply Int.bmod_eq_of_le
  · have : ((16 : Nat) : Int) / 2 = 8 := by decide
    omega
  · have : (((16 : Nat) : Int) + 1) / 2 = 8 := by decide
    omega

theorem dec3_enc3 {v : Int} (h1 : -4 ≤ v) (h2 : v < 4) : dec3 (enc3 v) = v := by
  unfold dec3 enc3
  rw [BitVec.toInt_ofInt]
  show v.bmod 8 = v
  apply Int.bmod_eq_of_le
  · have : ((8 : Nat) : Int) / 2 = 4 := by decide
    omega
  · have : (((8 : Nat) : Int) + 1) / 2 = 4 := by decide
    omega

theorem dec10_enc10 {v : Nat} (h : v < 1024) : dec10 (enc10 v) = v := by
  unfold dec10 enc10
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem dec5_enc5 {v : Nat} (h : v < 32) : dec5 (enc5 v) = v := by
  unfold dec5 enc5
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem dec3u_enc3u {v : Nat} (h : v < 8) : dec3u (enc3u v) = v := by
  unfold dec3u enc3u
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem dec4u_enc4u {v : Nat} (h : v < 16) : dec4u (enc4u v) = v := by
  unfold dec4u enc4u
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

def packW0 (ampX ampY : Int) (phaseAmp : Int) : BitVec 32 :=
  setW0 (enc8 ampX) (enc8 ampY) (enc16 phaseAmp)

def packW1 (conf tunnelAcc flags bias fw0 fw1 wormholeDir : Int) : BitVec 32 :=
  setW1 (enc10 conf.toNat) (enc5 tunnelAcc.toNat) (enc3u flags.toNat)
    (enc4 bias) (enc3 fw0) (enc3 fw1) (enc4u wormholeDir.toNat)

theorem roundtrip_ampX {x : Int} (h1 : -127 ≤ x) (h2 : x ≤ 127) :
    dec8 (getAmpX (packW0 x 0 0)) = x := by
  unfold packW0
  rw [getAmpX_setW0]
  exact dec8_enc8 (by omega) (by omega)

theorem roundtrip_ampY {y : Int} (h1 : -127 ≤ y) (h2 : y ≤ 127) :
    dec8 (getAmpY (packW0 0 y 0)) = y := by
  unfold packW0
  rw [getAmpY_setW0]
  exact dec8_enc8 (by omega) (by omega)

theorem roundtrip_phaseAmp {p : Int} (h1 : -16000 ≤ p) (h2 : p ≤ 16000) :
    dec16 (getPhaseAmp (packW0 0 0 p)) = p := by
  unfold packW0
  rw [getPhaseAmp_setW0]
  exact dec16_enc16 (by omega) (by omega)

theorem roundtrip_conf {c : Nat} (h : c ≤ 1023) :
    dec10 (getConf (packW1 c 0 0 0 0 0 0)) = c := by
  unfold packW1
  rw [getConf_setW1]
  exact dec10_enc10 (by omega)

theorem roundtrip_bias {b : Int} (h1 : -8 ≤ b) (h2 : b ≤ 7) :
    dec4 (getBias (packW1 0 0 0 b 0 0 0)) = b := by
  unfold packW1
  rw [getBias_setW1]
  exact dec4_enc4 (by omega) (by omega)

theorem roundtrip_fw0 {f : Int} (h1 : -4 ≤ f) (h2 : f ≤ 3) :
    dec3 (getFw0 (packW1 0 0 0 0 f 0 0)) = f := by
  unfold packW1
  rw [getFw0_setW1]
  exact dec3_enc3 (by omega) (by omega)

theorem roundtrip_fw1 {f : Int} (h1 : -4 ≤ f) (h2 : f ≤ 3) :
    dec3 (getFw1 (packW1 0 0 0 0 0 f 0)) = f := by
  unfold packW1
  rw [getFw1_setW1]
  exact dec3_enc3 (by omega) (by omega)

def tanh64Lut (i : Nat) : Int := min 127 (Int.ofNat ((128 * i) / (i + 64)))

theorem tanh64Lut_eq (i : Nat) :
    tanh64Lut i = Int.ofNat (127 - 8191 / (i + 64)) := by
  unfold tanh64Lut
  have hq : (128 * i) / (i + 64) = 127 - 8191 / (i + 64) := by
    have hd64 : 64 ≤ i + 64 := by omega
    have hdpos : 0 < i + 64 := by omega
    apply Nat.div_eq_of_lt_le
    · have h1 : (8191 / (i + 64)) * (i + 64) ≤ 8191 :=
        Nat.div_mul_le_self 8191 (i + 64)
      have hrm : (8191 / (i + 64)) * (i + 64) + 8191 % (i + 64) = 8191 := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod 8191 (i + 64)
      have hmod : 8191 % (i + 64) < i + 64 := Nat.mod_lt 8191 hdpos
      have h2 : (127 - 8191 / (i + 64)) * (i + 64)
          = 127 * (i + 64) - (8191 / (i + 64)) * (i + 64) := Nat.sub_mul ..
      rw [h2]
      omega
    · have h1 : (8191 / (i + 64)) * (i + 64) ≤ 8191 :=
        Nat.div_mul_le_self 8191 (i + 64)
      have hle : 8191 / (i + 64) ≤ 127 := by
        rw [Nat.div_le_iff_le_mul hdpos]
        omega
      have h3 : (127 - 8191 / (i + 64) + 1) * (i + 64)
          = 128 * (i + 64) - (8191 / (i + 64)) * (i + 64) := by
        have hq' : 127 - 8191 / (i + 64) + 1 = 128 - 8191 / (i + 64) := by omega
        rw [hq', Nat.sub_mul]
      rw [h3]
      omega
  rw [hq]
  rw [Int.min_comm, Int.min_def]
  have hle : ((127 - 8191 / (i + 64) : Nat) : Int) ≤ 127 := by
    exact Int.ofNat_le.mpr (Nat.sub_le _ _)
  exact ite_eq_left hle

theorem tanh64Lut_mono {i j : Nat} (h : i ≤ j) : tanh64Lut i ≤ tanh64Lut j := by
  rw [tanh64Lut_eq, tanh64Lut_eq]
  apply Int.ofNat_le.mpr
  exact Nat.sub_le_sub_left
    (Nat.div_le_div_left (by omega) (by omega)) 127

theorem tanh64Lut_bounds (i : Nat) : 0 ≤ tanh64Lut i ∧ tanh64Lut i ≤ 127 := by
  rw [tanh64Lut_eq]
  constructor
  · exact Int.natCast_nonneg _
  · exact Int.ofNat_le.mpr (Nat.sub_le _ _)

def intTanh64Fast (x : Int) : Int :=
  let ax := x.natAbs
  let y := if ax < 512 then tanh64Lut ax else 127
  if x < 0 then -y else y

theorem intTanh64Fast_bounds (x : Int) :
    -127 ≤ intTanh64Fast x ∧ intTanh64Fast x ≤ 127 := by
  unfold intTanh64Fast
  dsimp only
  have hb : 0 ≤ tanh64Lut x.natAbs ∧ tanh64Lut x.natAbs ≤ 127 :=
    tanh64Lut_bounds _
  split
  · split <;> omega
  · split <;> omega

theorem intTanh64Fast_neg (x : Int) : intTanh64Fast (-x) = -intTanh64Fast x := by
  by_cases hx0' : x = 0
  · subst hx0'
    unfold intTanh64Fast
    simp [tanh64Lut, Int.min_def]
  · unfold intTanh64Fast
    rw [Int.natAbs_neg]
    by_cases hx : x < 0
    · have hnx : ¬ (-x) < 0 := by omega
      rw [ite_eq_left hx, ite_eq_right hnx, Int.neg_neg]
    · have hx0 : 0 ≤ x := by omega
      have hnx : (-x) < 0 := by omega
      rw [ite_eq_right hx, ite_eq_left hnx]

theorem intTanh64Fast_mono {x y : Int} (hx : 0 ≤ x) (hxy : x ≤ y) :
    intTanh64Fast x ≤ intTanh64Fast y := by
  unfold intTanh64Fast
  dsimp only
  have hy : 0 ≤ y := by omega
  have hnat : x.natAbs ≤ y.natAbs := by
    apply Int.ofNat_le.mp
    rw [Int.natAbs_of_nonneg hx, Int.natAbs_of_nonneg hy]
    exact hxy
  rw [ite_eq_right (by omega : ¬ x < 0), ite_eq_right (by omega : ¬ y < 0)]
  split
  · split
    · exact tanh64Lut_mono hnat
    · exact (tanh64Lut_bounds _).2
  · split
    · omega
    · omega

def rule110 (l c r : Bool) : Bool := (c ^^ r) || (!l && c && r)

def rule110Step32 (s : BitVec 32) : BitVec 32 :=
  (s ^^^ s.rotateLeft 1) ||| (~~~(s.rotateRight 1) &&& s &&& s.rotateLeft 1)

def leftBit (s : BitVec 32) (k : Fin 32) : Bool := (s.rotateRight 1)[k]

def rightBit (s : BitVec 32) (k : Fin 32) : Bool := (s.rotateLeft 1)[k]

theorem leftBit_eq (s : BitVec 32) (k : Fin 32) :
    leftBit s k = s[(k.val + 1) % 32]'(Nat.mod_lt _ (by decide)) := by
  unfold leftBit
  rw [Fin.getElem_fin, BitVec.getElem_rotateRight k.isLt]
  split
  · congr 1
    omega
  · congr 1
    have hk : k.val = 31 := by have := k.isLt; omega
    rw [hk]

theorem rightBit_eq (s : BitVec 32) (k : Fin 32) :
    rightBit s k = s[(k.val + 31) % 32]'(Nat.mod_lt _ (by decide)) := by
  unfold rightBit
  rw [Fin.getElem_fin, BitVec.getElem_rotateLeft k.isLt]
  split
  · congr 1
    have hk : k.val = 0 := by omega
    rw [hk]
  · congr 1
    have hk : 1 ≤ k.val := by omega
    have hmod : (k.val + 31) % 32 = k.val - 1 := by
      have hsplit : k.val + 31 = 32 + (k.val - 1) := by omega
      rw [hsplit, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt] <;> omega
    omega

theorem rule110Step32_eq (s : BitVec 32) (k : Fin 32) :
    (rule110Step32 s)[k] = rule110 (leftBit s k) (s[k]) (rightBit s k) := by
  unfold rule110Step32 rule110 leftBit rightBit
  rw [Fin.getElem_fin]
  rw [BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_and,
    BitVec.getElem_not]
  cases s[↑k] <;> cases (s.rotateLeft 1)[↑k] <;> cases (s.rotateRight 1)[↑k] <;> rfl

end FiberFold
