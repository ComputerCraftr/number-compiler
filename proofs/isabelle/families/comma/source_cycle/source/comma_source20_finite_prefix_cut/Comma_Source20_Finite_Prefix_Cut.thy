theory Comma_Source20_Finite_Prefix_Cut
  imports Comma_Source20_Prelude.Comma_Source20_Prelude
begin

ML_file "../../../shared/arithmetic/comma_entry_arithmetic/Proof_Dependency_Audit.ML"

text \<open>An interior source20 fixed-sector cut is a closed period displacement.
The final crossing is separately supplied by the checked small-sector path.
This theorem does not authenticate a serialized runtime table.\<close>

lemma comma_source_fixed_sector_period_cut:
  fixes f p k n i L :: nat
  assumes source: "comma_sector f p k"
    and upper: "comma_fixed_iter f n k < (f+1)*10^p"
    and bound: "i \<le> n"
    and positive: "0 < L"
    and close: "10 dvd L*f"
  shows "comma_literal_path i k
    (k + (i div L) * comma_period_displacement f (k mod 10) L +
      comma_period_displacement f (k mod 10) (i mod L))"
proof -
  have monotone: "comma_fixed_iter f i k \<le> comma_fixed_iter f n k"
    by (rule comma_source_fixed_iter_mono[OF bound])
  have inside: "comma_fixed_iter f i k < (f+1)*10^p" using monotone upper by simp
  have path: "comma_literal_path i k (comma_fixed_iter f i k)"
    by (rule comma_source_fixed_sector_path[OF source inside])
  have split: "i = (i div L)*L + i mod L" by simp
  have point: "comma_fixed_iter f i k =
      k + (i div L) * comma_period_displacement f (k mod 10) L +
        comma_period_displacement f (k mod 10) (i mod L)"
    by (rule comma_source_fixed_period_eval[OF close split])
  show ?thesis using path point by simp
qed


definition comma_source20_small_sector_receipts :: "(nat \<times> nat \<times> nat) list" where
  "comma_source20_small_sector_receipts =
    [(107,2,260),
      (260,3,327),
      (327,1,401),
      (401,3,564),
      (564,1,610),
      (610,3,709),
      (709,1,807),
      (807,2,944),
      (944,2,1024),
      (1024,22,2037),
      (2037,19,3026),
      (3026,21,4050),
      (4050,23,5063),
      (5063,16,6024),
      (6024,23,7063),
      (7063,19,8037),
      (8037,17,9044),
      (9044,19,10057),
      (10057,217,20025),
      (20025,192,30030),
      (30030,209,40038),
      (40038,226,50023),
      (50023,167,60019),
      (60019,179,70064),
      (70064,192,80009),
      (80009,172,90046),
      (90046,185,100003)]"

lemma comma_source20_small_sector_receipts_exact:
  "list_all (\<lambda>(source,steps,target). comma_unique_literal_path steps source target)
    comma_source20_small_sector_receipts"
  unfolding comma_source20_small_sector_receipts_def
  using comma_source20_small_unique_00
    comma_source20_small_unique_01
    comma_source20_small_unique_02
    comma_source20_small_unique_03
    comma_source20_small_unique_04
    comma_source20_small_unique_05
    comma_source20_small_unique_06
    comma_source20_small_unique_07
    comma_source20_small_unique_08
    comma_source20_small_unique_09
    comma_source20_small_unique_10
    comma_source20_small_unique_11
    comma_source20_small_unique_12
    comma_source20_small_unique_13
    comma_source20_small_unique_14
    comma_source20_small_unique_15
    comma_source20_small_unique_16
    comma_source20_small_unique_17
    comma_source20_small_unique_18
    comma_source20_small_unique_19
    comma_source20_small_unique_20
    comma_source20_small_unique_21
    comma_source20_small_unique_22
    comma_source20_small_unique_23
    comma_source20_small_unique_24
    comma_source20_small_unique_25
    comma_source20_small_unique_26
  by simp

lemma comma_source20_small_sector_receipt_cut:
  assumes receipt: "(k,Suc n,target) \<in> set comma_source20_small_sector_receipts"
    and source: "comma_sector f p k"
    and upper: "comma_fixed_iter f n k < (f+1)*10^p"
    and bound: "i \<le> n" and positive: "0 < L" and close: "10 dvd L*f"
  shows "comma_literal_path i k
    (k + (i div L) * comma_period_displacement f (k mod 10) L +
      comma_period_displacement f (k mod 10) (i mod L))"
    and "comma_unique_literal_path (Suc n) k target"
proof -
  show "comma_literal_path i k
    (k + (i div L) * comma_period_displacement f (k mod 10) L +
      comma_period_displacement f (k mod 10) (i mod L))"
    by (rule comma_source_fixed_sector_period_cut[OF source upper bound positive close])
  show "comma_unique_literal_path (Suc n) k target"
  proof -
    have all: "\<forall>x\<in>set comma_source20_small_sector_receipts.
        case x of (source,steps,destination) \<Rightarrow> comma_unique_literal_path steps source destination"
      using comma_source20_small_sector_receipts_exact by (simp only: list_all_iff)
    have "(case (k,Suc n,target) of (source,steps,destination) \<Rightarrow>
        comma_unique_literal_path steps source destination)"
      using all receipt by blast
    then show ?thesis by simp
  qed
qed

ML \<open>
  val checked = @{thms comma_source_fixed_sector_period_cut comma_source20_small_sector_receipts_exact
    comma_source20_small_sector_receipt_cut comma_source20_to_p5_unique comma_source_startup_unique};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Source20 finite prefix cut"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
