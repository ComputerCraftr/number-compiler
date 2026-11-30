theory Comma_Source20_Finite_Prefix_Program
  imports Comma_Source20_Finite_Prefix_Cut.Comma_Source20_Finite_Prefix_Cut
begin

datatype comma_source20_sector_program = Comma_Source20_Sector nat nat nat nat nat nat nat "nat list"

fun comma_source20_sector_program_checked :: "comma_source20_sector_program \<Rightarrow> bool" where
  "comma_source20_sector_program_checked (Comma_Source20_Sector source duration target f p L period displacements) =
    (comma_unique_literal_path duration source target \<and> 0 < duration \<and>
     comma_sector f p source \<and> 0 < L \<and> 10 dvd L*f \<and>
     comma_fixed_iter f (duration-1) source < (f+1)*10^p \<and>
     period = comma_period_displacement f (source mod 10) L \<and>
     displacements = map (comma_period_displacement f (source mod 10)) [0..<L])"

definition comma_source20_finite_programs :: "comma_source20_sector_program list" where
  "comma_source20_finite_programs = [
    Comma_Source20_Sector 107 2 260 1 2 10 460 [0,71,152,243,244,255,276,307,348,399],
    Comma_Source20_Sector 260 3 327 2 2 5 210 [0,2,24,66,128],
    Comma_Source20_Sector 327 1 401 3 2 10 480 [0,73,76,109,172,265,288,341,424,437],
    Comma_Source20_Sector 401 3 564 4 2 5 270 [0,14,68,162,196],
    Comma_Source20_Sector 564 1 610 5 2 2 140 [0,45],
    Comma_Source20_Sector 610 3 709 6 2 5 230 [0,6,72,98,184],
    Comma_Source20_Sector 709 1 807 7 2 10 520 [0,97,164,201,208,285,332,349,436,493],
    Comma_Source20_Sector 807 2 944 8 2 5 290 [0,78,136,174,192],
    Comma_Source20_Sector 944 2 1024 9 2 10 540 [0,49,88,117,136,145,244,333,412,481],
    Comma_Source20_Sector 1024 22 2037 1 3 10 460 [0,41,92,153,224,305,396,397,408,429],
    Comma_Source20_Sector 2037 19 3026 2 3 5 260 [0,72,164,176,208],
    Comma_Source20_Sector 3026 21 4050 3 3 10 480 [0,63,156,179,232,315,328,371,444,447],
    Comma_Source20_Sector 4050 23 5063 4 3 5 220 [0,4,48,132,156],
    Comma_Source20_Sector 5063 16 6024 5 3 2 120 [0,35],
    Comma_Source20_Sector 6024 23 7063 6 3 5 230 [0,46,52,118,144],
    Comma_Source20_Sector 7063 19 8037 7 3 10 520 [0,37,44,121,168,185,272,329,356,453],
    Comma_Source20_Sector 8037 17 9044 8 3 5 290 [0,78,136,174,192],
    Comma_Source20_Sector 9044 19 10057 9 3 10 540 [0,49,88,117,136,145,244,333,412,481],
    Comma_Source20_Sector 10057 217 20025 1 4 10 460 [0,71,152,243,244,255,276,307,348,399],
    Comma_Source20_Sector 20025 192 30030 2 4 5 260 [0,52,124,216,228],
    Comma_Source20_Sector 30030 209 40038 3 4 10 480 [0,3,36,99,192,215,268,351,364,407],
    Comma_Source20_Sector 40038 226 50023 4 4 5 220 [0,84,108,172,176],
    Comma_Source20_Sector 50023 167 60019 5 4 2 120 [0,35],
    Comma_Source20_Sector 60019 179 70064 6 4 5 280 [0,96,152,168,244],
    Comma_Source20_Sector 70064 192 80009 7 4 10 520 [0,47,64,151,208,235,332,399,436,443],
    Comma_Source20_Sector 80009 172 90046 8 4 5 290 [0,98,176,234,272],
    Comma_Source20_Sector 90046 185 100003 9 4 10 540 [0,69,128,177,216,245,264,273,372,461]]"

fun comma_source20_program_chain :: "nat \<Rightarrow> comma_source20_sector_program list \<Rightarrow> bool" where
  "comma_source20_program_chain source [] = (source=100003)"
| "comma_source20_program_chain source (Comma_Source20_Sector start duration target f p L period offsets # tail) =
    (source=start \<and> comma_source20_program_chain target tail)"

fun comma_source20_program_duration :: "comma_source20_sector_program list \<Rightarrow> nat" where
  "comma_source20_program_duration [] = 0"
| "comma_source20_program_duration (Comma_Source20_Sector start duration target f p L period offsets # tail) =
    duration + comma_source20_program_duration tail"

lemma comma_source20_program_chain_exact:
  "comma_source20_program_chain 107 comma_source20_finite_programs"
  "comma_source20_program_duration comma_source20_finite_programs = 1936"
  by (simp_all add: comma_source20_finite_programs_def)

lemma comma_source20_sector_bound_00:
  "comma_fixed_iter 1 1 107 = 178"
  using comma_source_fixed_period_eval
    [where L=10 and f=1 and n=1 and t=0 and j=1 and k=107]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_01:
  "comma_fixed_iter 2 2 260 = 284"
  using comma_source_fixed_period_eval
    [where L=5 and f=2 and n=2 and t=0 and j=2 and k=260]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_02:
  "comma_fixed_iter 3 0 327 = 327"
  using comma_source_fixed_period_eval
    [where L=10 and f=3 and n=0 and t=0 and j=0 and k=327]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_03:
  "comma_fixed_iter 4 2 401 = 469"
  using comma_source_fixed_period_eval
    [where L=5 and f=4 and n=2 and t=0 and j=2 and k=401]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_04:
  "comma_fixed_iter 5 0 564 = 564"
  using comma_source_fixed_period_eval
    [where L=2 and f=5 and n=0 and t=0 and j=0 and k=564]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_05:
  "comma_fixed_iter 6 2 610 = 682"
  using comma_source_fixed_period_eval
    [where L=5 and f=6 and n=2 and t=0 and j=2 and k=610]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_06:
  "comma_fixed_iter 7 0 709 = 709"
  using comma_source_fixed_period_eval
    [where L=10 and f=7 and n=0 and t=0 and j=0 and k=709]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_07:
  "comma_fixed_iter 8 1 807 = 885"
  using comma_source_fixed_period_eval
    [where L=5 and f=8 and n=1 and t=0 and j=1 and k=807]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_08:
  "comma_fixed_iter 9 1 944 = 993"
  using comma_source_fixed_period_eval
    [where L=10 and f=9 and n=1 and t=0 and j=1 and k=944]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_09:
  "comma_fixed_iter 1 21 1024 = 1985"
  using comma_source_fixed_period_eval
    [where L=10 and f=1 and n=21 and t=2 and j=1 and k=1024]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_10:
  "comma_fixed_iter 2 18 2037 = 2993"
  using comma_source_fixed_period_eval
    [where L=5 and f=2 and n=18 and t=3 and j=3 and k=2037]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_11:
  "comma_fixed_iter 3 20 3026 = 3986"
  using comma_source_fixed_period_eval
    [where L=10 and f=3 and n=20 and t=2 and j=0 and k=3026]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_12:
  "comma_fixed_iter 4 22 4050 = 4978"
  using comma_source_fixed_period_eval
    [where L=5 and f=4 and n=22 and t=4 and j=2 and k=4050]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_13:
  "comma_fixed_iter 5 15 5063 = 5938"
  using comma_source_fixed_period_eval
    [where L=2 and f=5 and n=15 and t=7 and j=1 and k=5063]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_14:
  "comma_fixed_iter 6 22 6024 = 6996"
  using comma_source_fixed_period_eval
    [where L=5 and f=6 and n=22 and t=4 and j=2 and k=6024]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_15:
  "comma_fixed_iter 7 18 7063 = 7939"
  using comma_source_fixed_period_eval
    [where L=10 and f=7 and n=18 and t=1 and j=8 and k=7063]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_16:
  "comma_fixed_iter 8 16 8037 = 8985"
  using comma_source_fixed_period_eval
    [where L=5 and f=8 and n=16 and t=3 and j=1 and k=8037]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_17:
  "comma_fixed_iter 9 18 9044 = 9996"
  using comma_source_fixed_period_eval
    [where L=10 and f=9 and n=18 and t=1 and j=8 and k=9044]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_18:
  "comma_fixed_iter 1 216 10057 = 19993"
  using comma_source_fixed_period_eval
    [where L=10 and f=1 and n=216 and t=21 and j=6 and k=10057]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_19:
  "comma_fixed_iter 2 191 20025 = 29957"
  using comma_source_fixed_period_eval
    [where L=5 and f=2 and n=191 and t=38 and j=1 and k=20025]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_20:
  "comma_fixed_iter 3 208 30030 = 39994"
  using comma_source_fixed_period_eval
    [where L=10 and f=3 and n=208 and t=20 and j=8 and k=30030]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_21:
  "comma_fixed_iter 4 225 40038 = 49938"
  using comma_source_fixed_period_eval
    [where L=5 and f=4 and n=225 and t=45 and j=0 and k=40038]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_22:
  "comma_fixed_iter 5 166 50023 = 59983"
  using comma_source_fixed_period_eval
    [where L=2 and f=5 and n=166 and t=83 and j=0 and k=50023]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_23:
  "comma_fixed_iter 6 178 60019 = 69987"
  using comma_source_fixed_period_eval
    [where L=5 and f=6 and n=178 and t=35 and j=3 and k=60019]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_24:
  "comma_fixed_iter 7 191 70064 = 79991"
  using comma_source_fixed_period_eval
    [where L=10 and f=7 and n=191 and t=19 and j=1 and k=70064]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_25:
  "comma_fixed_iter 8 171 80009 = 89967"
  using comma_source_fixed_period_eval
    [where L=5 and f=8 and n=171 and t=34 and j=1 and k=80009]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)

lemma comma_source20_sector_bound_26:
  "comma_fixed_iter 9 184 90046 = 99982"
  using comma_source_fixed_period_eval
    [where L=10 and f=9 and n=184 and t=18 and j=4 and k=90046]
  by (simp add: comma_period_displacement_def comma_source_sum_numeral)


lemma comma_source20_finite_programs_checked:
  "list_all comma_source20_sector_program_checked comma_source20_finite_programs"
  unfolding comma_source20_finite_programs_def
  using comma_source20_sector_bound_00
    comma_source20_sector_bound_01
    comma_source20_sector_bound_02
    comma_source20_sector_bound_03
    comma_source20_sector_bound_04
    comma_source20_sector_bound_05
    comma_source20_sector_bound_06
    comma_source20_sector_bound_07
    comma_source20_sector_bound_08
    comma_source20_sector_bound_09
    comma_source20_sector_bound_10
    comma_source20_sector_bound_11
    comma_source20_sector_bound_12
    comma_source20_sector_bound_13
    comma_source20_sector_bound_14
    comma_source20_sector_bound_15
    comma_source20_sector_bound_16
    comma_source20_sector_bound_17
    comma_source20_sector_bound_18
    comma_source20_sector_bound_19
    comma_source20_sector_bound_20
    comma_source20_sector_bound_21
    comma_source20_sector_bound_22
    comma_source20_sector_bound_23
    comma_source20_sector_bound_24
    comma_source20_sector_bound_25
    comma_source20_sector_bound_26
    comma_source20_small_unique_00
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
  by (simp add: comma_sector_def comma_period_displacement_def comma_source_sum_numeral
    upt_conv_Cons upt_conv_Nil)

lemma comma_source20_program_cut_exact:
  assumes program: "comma_source20_sector_program_checked
      (Comma_Source20_Sector source duration target f p L period displacements)"
    and cut: "i < duration"
  shows "comma_literal_path i source
      (source + (i div L)*period + displacements!(i mod L))"
    and "comma_unique_literal_path duration source target"
proof -
  have facts: "comma_unique_literal_path duration source target" "0 < duration"
    "comma_sector f p source" "0 < L" "10 dvd L*f"
    "comma_fixed_iter f (duration-1) source < (f+1)*10^p"
    "period = comma_period_displacement f (source mod 10) L"
    "displacements = map (comma_period_displacement f (source mod 10)) [0..<L]"
    using program by simp_all
  have bound: "i \<le> duration-1" using cut facts(2) by arith
  have residue: "displacements!(i mod L) = comma_period_displacement f (source mod 10) (i mod L)"
    using facts(4,8) by simp
  have path: "comma_literal_path i source
      (source + (i div L)*comma_period_displacement f (source mod 10) L +
        comma_period_displacement f (source mod 10) (i mod L))"
    by (rule comma_source_fixed_sector_period_cut[OF facts(3,6) bound facts(4,5)])
  show "comma_literal_path i source (source + (i div L)*period + displacements!(i mod L))"
    using path facts(7) residue by simp
  show "comma_unique_literal_path duration source target" by (rule facts(1))
qed

lemma comma_source20_startup_edges:
  "comma_child 20 22" "comma_child 22 46" "comma_child 46 107"
  using comma_source_startup_unique_children by simp_all

ML \<open>
  val checked = @{thms comma_source20_finite_programs_checked comma_source20_program_chain_exact comma_source_startup_unique
    comma_source_startup_unique_children
    comma_source20_to_p5_unique comma_source_fixed_sector_period_cut
    comma_source20_program_cut_exact comma_source20_startup_edges};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Source20 finite prefix programs"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
ML_file "source20_prefix_export.ML"
ML \<open>val _ = Comma_Source20_Prefix_Export.publish @{context}\<close>
end
