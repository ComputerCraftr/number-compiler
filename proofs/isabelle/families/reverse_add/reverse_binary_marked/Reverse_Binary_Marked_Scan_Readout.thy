theory Reverse_Binary_Marked_Scan_Readout
  imports Reverse_Binary_Marked_Floor_Scan
begin

text \<open>The bounded source scan emits the least anchored tile, including
leading zeroes. Its forward and reflected values are the values used by any
signed affine floor observation. This is a mathematical source/readout
contract; it does not identify the Python scanner or binary band executor.\<close>

theorem binary_marked_scan_signed_readout:
  fixes word :: "int list" and p q g fuel scale :: nat and a b c :: real
  assumes digits: "set word \<subseteq> {0,1}" and zero: "0 \<in> set word" and one: "1 \<in> set word"
    and proper: "0 < p" "p < q" and factor: "0 < g" and coprime: "coprime q p"
    and denominator: "(2::nat)^length word-1 = g*q"
    and numerator: "binary_coefficient_value (rev word) = int (g*p)"
    and budget: "binary_marked_least_tiling word \<le> fuel"
  defines "period \<equiv> map (\<lambda>i. int ((2*((2^i*p) mod q)) div q))
    [0..<binary_marked_least_tiling word]"
  shows "binary_marked_period_scan fuel q p p = Some (length period)"
    "period = take (binary_marked_least_tiling word) word"
    "period \<noteq> []"
    "\<lfloor>(2::real)^scale *
      (a * (of_int (binary_coefficient_value (rev word)) / (2^length word-1)) +
       b * (of_int (binary_coefficient_value word) / (2^length word-1)) + c)\<rfloor> =
     \<lfloor>(2::real)^scale *
      (a * (of_int (binary_coefficient_value (rev period)) / (2^length period-1)) +
       b * (of_int (binary_coefficient_value period) / (2^length period-1)) + c)\<rfloor>"
proof -
  let ?first = "(LEAST n. 0 < n \<and> q dvd (2^n-1))"
  have least: "binary_marked_least_tiling word = ?first"
    by (rule binary_marked_source_least_tiling[OF digits zero one proper factor coprime denominator numerator])
  have enough: "?first \<le> fuel" using budget least by simp
  note scan = binary_marked_period_scan_source_rotation
    [OF digits zero one proper factor coprime denominator numerator enough]
  have emitted: "period = take (binary_marked_least_tiling word) word"
    unfolding period_def using scan(2) least by simp
  have nonempty: "word \<noteq> []" using one by auto
  obtain tile copies where tile: "tile = take (binary_marked_least_tiling word) word"
    and tile_nonempty: "tile \<noteq> []"
    and forward: "of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1) =
      of_int (binary_coefficient_value (rev tile)) / ((2::real)^length tile-1)"
    and reflected: "of_int (binary_coefficient_value word) / ((2::real)^length word-1) =
      of_int (binary_coefficient_value tile) / ((2::real)^length tile-1)"
    using binary_marked_least_bidirectional_cut[OF nonempty] by blast
  have same: "period = tile" using emitted tile by simp
  show "binary_marked_period_scan fuel q p p = Some (length period)"
    using scan(1) least by (simp add: period_def)
  show "period = take (binary_marked_least_tiling word) word" by (rule emitted)
  show "period \<noteq> []" using same tile_nonempty by simp
  show "\<lfloor>(2::real)^scale *
      (a * (of_int (binary_coefficient_value (rev word)) / (2^length word-1)) +
       b * (of_int (binary_coefficient_value word) / (2^length word-1)) + c)\<rfloor> =
     \<lfloor>(2::real)^scale *
      (a * (of_int (binary_coefficient_value (rev period)) / (2^length period-1)) +
       b * (of_int (binary_coefficient_value period) / (2^length period-1)) + c)\<rfloor>"
    using forward reflected same by simp
qed

text \<open>The negative coefficient path must round down after negation.
The exact-integer branch retains its endpoint; only the noninteger branch
subtracts one. This arithmetic rule does not assert a Python refinement.\<close>

lemma binary_marked_negative_floor:
  fixes x :: real and n :: int
  assumes floor: "\<lfloor>x\<rfloor> = n"
  shows "\<lfloor>-x\<rfloor> = -n - (if x = of_int n then 0 else 1)"
proof (cases "x = of_int n")
  case True
  then show ?thesis by simp
next
  case False
  have bounds: "of_int n < x" "x < of_int n + 1"
    using floor_correct[of x] floor False by linarith+
  have neg: "\<lfloor>-x\<rfloor> = -n-1"
  proof (rule floor_unique)
    show "of_int (-n-1) \<le> -x" using bounds(2) by (simp; linarith)
    show "-x < of_int (-n-1) + 1" using bounds(1) by (simp; linarith)
  qed
  show ?thesis using neg False by simp
qed

lemma binary_marked_negative_affine_floor:
  fixes source :: real and magnitude places :: nat and offset :: int
  defines "x \<equiv> (2::real)^places * real magnitude * source"
  shows "\<lfloor>(2::real)^places * (-real magnitude * source + of_int offset)\<rfloor> =
    -\<lfloor>x\<rfloor> - (if x = of_int \<lfloor>x\<rfloor> then 0 else 1) +
      offset * int ((2::nat)^places)"
proof -
  let ?shift = "offset * int ((2::nat)^places)"
  have decompose: "(2::real)^places * (-real magnitude * source + of_int offset) =
      -x + of_int ?shift"
    unfolding x_def by (simp add: algebra_simps)
  show ?thesis using binary_marked_negative_floor[of x "\<lfloor>x\<rfloor>"]
    by (simp only: decompose floor_add_int[symmetric])
qed

theorem binary_marked_scan_negative_affine:
  fixes word :: "int list" and p q g fuel magnitude places :: nat and offset :: int
  assumes digits: "set word \<subseteq> {0,1}" and zero: "0 \<in> set word" and one: "1 \<in> set word"
    and proper: "0 < p" "p < q" and factor: "0 < g" and coprime: "coprime q p"
    and denominator: "(2::nat)^length word-1 = g*q"
    and numerator: "binary_coefficient_value (rev word) = int (g*p)"
    and budget: "binary_marked_least_tiling word \<le> fuel"
  defines "period \<equiv> map (\<lambda>i. int ((2*((2^i*p) mod q)) div q))
    [0..<binary_marked_least_tiling word]"
  shows "binary_marked_period_scan fuel q p p = Some (length period)"
    "\<lfloor>(2::real)^places * (-real magnitude *
        (of_int (binary_coefficient_value (rev word)) / (2^length word-1)) + of_int offset)\<rfloor> =
      -\<lfloor>(2::real)^places * real magnitude *
        (of_int (binary_coefficient_value (rev period)) / (2^length period-1))\<rfloor> -
      (if (2::real)^places * real magnitude *
        (of_int (binary_coefficient_value (rev period)) / (2^length period-1)) =
        of_int \<lfloor>(2::real)^places * real magnitude *
          (of_int (binary_coefficient_value (rev period)) / (2^length period-1))\<rfloor>
       then 0 else 1) + offset * int ((2::nat)^places)"
proof -
  note scan_result = binary_marked_scan_signed_readout(1)
    [OF digits zero one proper factor coprime denominator numerator budget, folded period_def]
  note joined = binary_marked_scan_signed_readout(4)
    [where a="-real magnitude" and b=0 and c="of_int offset" and scale=places,
      OF digits zero one proper factor coprime denominator numerator budget, folded period_def]
  show "binary_marked_period_scan fuel q p p = Some (length period)" by (rule scan_result)
  show "\<lfloor>(2::real)^places * (-real magnitude *
        (of_int (binary_coefficient_value (rev word)) / (2^length word-1)) + of_int offset)\<rfloor> =
      -\<lfloor>(2::real)^places * real magnitude *
        (of_int (binary_coefficient_value (rev period)) / (2^length period-1))\<rfloor> -
      (if (2::real)^places * real magnitude *
        (of_int (binary_coefficient_value (rev period)) / (2^length period-1)) =
        of_int \<lfloor>(2::real)^places * real magnitude *
          (of_int (binary_coefficient_value (rev period)) / (2^length period-1))\<rfloor>
       then 0 else 1) + offset * int ((2::nat)^places)"
    using joined binary_marked_negative_affine_floor
      [where source="of_int (binary_coefficient_value (rev period)) / ((2::real)^length period-1)"
        and magnitude=magnitude and places=places and offset=offset]
    by simp
qed

ML \<open>
  val checked = @{thms binary_marked_scan_signed_readout binary_marked_negative_floor
    binary_marked_negative_affine_floor binary_marked_scan_negative_affine};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted marked scan readout";
\<close>
end
