module

public import ComplexityFMCInclusion.LocalCertFast
public import ComplexityFMCInclusion.LocalCertShards.Shard01
public import ComplexityFMCInclusion.LocalCertShards.Shard02
public import ComplexityFMCInclusion.LocalCertShards.Shard03
public import ComplexityFMCInclusion.LocalCertShards.Shard04
public import ComplexityFMCInclusion.LocalCertShards.Shard05
public import ComplexityFMCInclusion.LocalCertShards.Shard06
public import ComplexityFMCInclusion.LocalCertShards.Shard07
public import ComplexityFMCInclusion.LocalCertShards.Shard08
public import ComplexityFMCInclusion.LocalCertShards.Shard09
public import ComplexityFMCInclusion.LocalCertShards.Shard10
public import ComplexityFMCInclusion.LocalCertShards.Shard11
public import ComplexityFMCInclusion.LocalCertShards.Shard12
public import ComplexityFMCInclusion.LocalCertShards.Shard13
public import ComplexityFMCInclusion.LocalCertShards.Shard14
public import ComplexityFMCInclusion.LocalCertShards.Shard15
public import ComplexityFMCInclusion.LocalCertShards.Shard16

set_option Elab.async false
set_option autoImplicit false


@[expose] public section

namespace ComplexityFMCInclusion

theorem all_profiles_0_verified :
    ∀ prof ∈ profilesOfCount 0,
      let sys := prof.toGateSystem
      sys.Valid ∧
      reentrySet sys.P = sys.E ∧
      (∀ w : List (Fin prof.alphabetSize),
        (additiveSeries sys.P sys.Q).coeff w = 0 ∨ (additiveSeries sys.P sys.Q).coeff w = 1) ∧
      (additiveSeries sys.P sys.Q).coeff [] = 0 ∧
      (∀ w ∈ sys.D, (additiveSeries sys.P sys.Q).coeff w = 1) ∧
      (∀ w : List (Fin prof.alphabetSize),
        (additiveSeries sys.P sys.Q).coeff w ≠ 0 → w.length ≤ 61) ∧
      (additiveSeries sys.P sys.Q).IsPoly :=
  checkSliceFast_sound (profilesOfCount 0) profiles_0_ok

theorem all_profiles_1_verified :
    ∀ prof ∈ profilesOfCount 1,
      let sys := prof.toGateSystem
      sys.Valid ∧
      reentrySet sys.P = sys.E ∧
      (∀ w : List (Fin prof.alphabetSize),
        (additiveSeries sys.P sys.Q).coeff w = 0 ∨ (additiveSeries sys.P sys.Q).coeff w = 1) ∧
      (additiveSeries sys.P sys.Q).coeff [] = 0 ∧
      (∀ w ∈ sys.D, (additiveSeries sys.P sys.Q).coeff w = 1) ∧
      (∀ w : List (Fin prof.alphabetSize),
        (additiveSeries sys.P sys.Q).coeff w ≠ 0 → w.length ≤ 61) ∧
      (additiveSeries sys.P sys.Q).IsPoly :=
  checkSliceFast_sound (profilesOfCount 1) profiles_1_ok

theorem all_profiles_2_verified :
    ∀ prof ∈ profilesOfCount 2,
      let sys := prof.toGateSystem
      sys.Valid ∧
      reentrySet sys.P = sys.E ∧
      (∀ w : List (Fin prof.alphabetSize),
        (additiveSeries sys.P sys.Q).coeff w = 0 ∨ (additiveSeries sys.P sys.Q).coeff w = 1) ∧
      (additiveSeries sys.P sys.Q).coeff [] = 0 ∧
      (∀ w ∈ sys.D, (additiveSeries sys.P sys.Q).coeff w = 1) ∧
      (∀ w : List (Fin prof.alphabetSize),
        (additiveSeries sys.P sys.Q).coeff w ≠ 0 → w.length ≤ 61) ∧
      (additiveSeries sys.P sys.Q).IsPoly := by
  intro prof hmem
  have h0 : prof ∈ (profilesOfCount 2).drop 0 := by simpa using hmem
  rcases mem_drop_split (profilesOfCount 2) 0 82 h0 with h | h0
  · exact checkProfileFast_sound prof (profiles_2_slice_01_ok prof h)
  rcases mem_drop_split (profilesOfCount 2) 82 98 h0 with h | h0
  · exact checkProfileFast_sound prof (profiles_2_slice_02_ok prof h)
  rcases mem_drop_split (profilesOfCount 2) 180 98 h0 with h | h0
  · exact checkProfileFast_sound prof (profiles_2_slice_03_ok prof h)
  rcases mem_drop_split (profilesOfCount 2) 278 98 h0 with h | h0
  · exact checkProfileFast_sound prof (profiles_2_slice_04_ok prof h)
  rcases mem_drop_split (profilesOfCount 2) 376 98 h0 with h | h0
  · exact checkProfileFast_sound prof (profiles_2_slice_05_ok prof h)
  rcases mem_drop_split (profilesOfCount 2) 474 98 h0 with h | h0
  · exact checkProfileFast_sound prof (profiles_2_slice_06_ok prof h)
  rcases mem_drop_split (profilesOfCount 2) 572 98 h0 with h | h0
  · exact checkProfileFast_sound prof (profiles_2_slice_07_ok prof h)
  rcases mem_drop_split (profilesOfCount 2) 670 98 h0 with h | h0
  · exact checkProfileFast_sound prof (profiles_2_slice_08_ok prof h)
  rcases mem_drop_split (profilesOfCount 2) 768 98 h0 with h | h0
  · exact checkProfileFast_sound prof (profiles_2_slice_09_ok prof h)
  rcases mem_drop_split (profilesOfCount 2) 866 98 h0 with h | h0
  · exact checkProfileFast_sound prof (profiles_2_slice_10_ok prof h)
  rcases mem_drop_split (profilesOfCount 2) 964 98 h0 with h | h0
  · exact checkProfileFast_sound prof (profiles_2_slice_11_ok prof h)
  rcases mem_drop_split (profilesOfCount 2) 1062 98 h0 with h | h0
  · exact checkProfileFast_sound prof (profiles_2_slice_12_ok prof h)
  rcases mem_drop_split (profilesOfCount 2) 1160 98 h0 with h | h0
  · exact checkProfileFast_sound prof (profiles_2_slice_13_ok prof h)
  rcases mem_drop_split (profilesOfCount 2) 1258 98 h0 with h | h0
  · exact checkProfileFast_sound prof (profiles_2_slice_14_ok prof h)
  rcases mem_drop_split (profilesOfCount 2) 1356 98 h0 with h | h0
  · exact checkProfileFast_sound prof (profiles_2_slice_15_ok prof h)
  rcases mem_drop_split (profilesOfCount 2) 1454 98 h0 with h | hrem
  · exact checkProfileFast_sound prof (profiles_2_slice_16_ok prof h)
  · have hnil : (profilesOfCount 2).drop 1552 = [] :=
      List.drop_eq_nil_iff.mpr (by rw [profilesOfCount_2_length])
    rw [hnil] at hrem
    exact absurd hrem (by simp)

theorem all_local_profiles_verified (k : ℕ) (hk : k ≤ 2) :
    ∀ prof ∈ profilesOfCount k,
      let sys := prof.toGateSystem
      sys.Valid ∧
      reentrySet sys.P = sys.E ∧
      (∀ w : List (Fin prof.alphabetSize),
        (additiveSeries sys.P sys.Q).coeff w = 0 ∨ (additiveSeries sys.P sys.Q).coeff w = 1) ∧
      (additiveSeries sys.P sys.Q).coeff [] = 0 ∧
      (∀ w ∈ sys.D, (additiveSeries sys.P sys.Q).coeff w = 1) ∧
      (∀ w : List (Fin prof.alphabetSize),
        (additiveSeries sys.P sys.Q).coeff w ≠ 0 → w.length ≤ 61) ∧
      (additiveSeries sys.P sys.Q).IsPoly := by
  match k with
  | 0 => exact all_profiles_0_verified
  | 1 => exact all_profiles_1_verified
  | 2 => exact all_profiles_2_verified
  | _ + 3 => omega

end ComplexityFMCInclusion
