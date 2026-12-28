theory Double_Reverse_Seed196_Physical_Refinement
  imports Double_Reverse_Seed196_Aperture_Check.Double_Reverse_Seed196_Aperture_Check
begin

text \<open>Trimming removes a suffix of the raw multiplication output. Thus
any retained interior digit equals the corresponding untrimmed digit.\<close>

lemma reflected_trim_high_nth:
  assumes "i < length (reflected_trim_high xs)"
  shows "reflected_trim_high xs ! i = xs ! i"
  using assms by (simp add: reflected_trim_high_def dropWhile_eq_drop rev_drop nth_take)

lemma double_reverse_physical_interior_digit:
  assumes dec: "reflected_decimal w"
    and input: "i < length w"
    and out_bound: "i < length (reflected_physical_word 2 w)"
  shows "reflected_physical_word 2 w ! i =
    (2 * (rev w) ! i + (if i = 0 then 0 else t_carry ((rev w) ! (i-1)))) mod 10"
proof -
  let ?body = "fst (decimal_block_run 2 (rev w) 0)"
  let ?raw = "?body @ [snd (decimal_block_run 2 (rev w) 0)]"
  have decimal: "reflected_decimal (rev w)" using dec by (simp add: list_all_iff)
  have length: "length ?body = length w" by (simp add: reflected_digit_pass_length)
  have raw: "reflected_physical_word 2 w = reflected_trim_high ?raw"
    by (simp add: reflected_physical_word_def reflected_padded_multiply_def Let_def)
  have "reflected_physical_word 2 w ! i = ?raw ! i"
    using reflected_trim_high_nth[of i ?raw] out_bound by (simp only: raw)
  also have "... = ?body ! i" using input length by (simp add: nth_append)
  also have "... = (2 * (rev w) ! i + (if i = 0 then 0 else t_carry ((rev w) ! (i-1)))) mod 10"
    using decimal_block_run_nth[OF decimal, of i False] input by simp
  finally show ?thesis .
qed

lemma aperture_physical_left_window:
  assumes dec: "reflected_decimal w" and positive: "0 < base"
    and input: "base+width \<le> length w"
    and out_bound: "base+width \<le> length (reflected_physical_word 2 w)"
  shows "take width (drop base (reflected_physical_word 2 w)) =
    aperture_row (take width (drop base (rev w))) ((rev w) ! (base-1)) False"
proof -
  let ?xs = "rev w"
  let ?body = "fst (decimal_block_run 2 ?xs 0)"
  let ?raw = "?body @ [snd (decimal_block_run 2 ?xs 0)]"
  have decimal: "reflected_decimal ?xs" using dec by (simp add: list_all_iff)
  have fit: "base+width \<le> length ?xs" using input by simp
  have bodylen: "length ?body = length w" by (simp add: reflected_digit_pass_length)
  have physical: "reflected_physical_word 2 w = reflected_trim_high ?raw"
    by (simp add: reflected_physical_word_def reflected_padded_multiply_def Let_def)
  have same: "take width (drop base (reflected_physical_word 2 w)) =
      take width (drop base ?body)"
  proof (rule nth_equalityI)
    show "length (take width (drop base (reflected_physical_word 2 w))) =
      length (take width (drop base ?body))" using input out_bound bodylen by simp
  next
    fix i assume i: "i < length (take width (drop base (reflected_physical_word 2 w)))"
    have wi: "i < width" using i out_bound by simp
    have out: "base+i < length (reflected_physical_word 2 w)" using wi out_bound by arith
    have inp: "base+i < length ?body" using wi input bodylen by arith
    have retained: "reflected_physical_word 2 w ! (base+i) = ?raw ! (base+i)"
      using reflected_trim_high_nth[of "base+i" ?raw] out by (simp only: physical)
    show "take width (drop base (reflected_physical_word 2 w)) ! i =
      take width (drop base ?body) ! i"
      using retained wi inp out by (simp add: nth_take nth_drop nth_append)
  qed
  show ?thesis using same aperture_left_pass_physical[OF decimal positive fit] by simp
qed

lemma aperture_physical_right_window:
  assumes dec: "reflected_decimal w" and room: "base+width < length w"
    and stable: "length (reflected_physical_word 2 w) = length w"
  shows "take width (drop base (rev (reflected_physical_word 2 w))) =
    aperture_row (take width (drop base w)) (w ! (base+width)) True"
proof (rule nth_equalityI)
  show "length (take width (drop base (rev (reflected_physical_word 2 w)))) =
    length (aperture_row (take width (drop base w)) (w ! (base+width)) True)"
    using room stable by (simp add: aperture_row_def)
next
  fix i assume i: "i < length (take width (drop base (rev (reflected_physical_word 2 w))))"
  have iw: "i < width" using i room stable by simp
  let ?n = "length w - Suc (base+i)"
  have bound: "base+i+1 < length w" using room iw by arith
  have ni: "?n < length w" "0 < ?n" using bound by arith+
  have inv: "length w - Suc ?n = base+i"
    "length w - Suc (?n-1) = Suc (base+i)" using bound by arith+
  note digit = double_reverse_physical_interior_digit[OF dec ni(1)]
  have out: "?n < length (reflected_physical_word 2 w)" using ni stable by simp
  have exact: "reflected_physical_word 2 w ! ?n =
    (2 * w ! (base+i) + t_carry (w ! Suc (base+i))) mod 10"
    using digit[OF out] ni inv by (simp add: rev_nth)
  have edge: "w ! Suc (base+i) = w ! (base+width)" if "\<not> Suc i < width"
    by (rule arg_cong[where f="nth w"]) (use iw that in arith)
  show "take width (drop base (rev (reflected_physical_word 2 w))) ! i =
    aperture_row (take width (drop base w)) (w ! (base+width)) True ! i"
    using iw room stable inv exact
    by (simp add: aperture_row_def aperture_carry_def double_reverse_first_pass_cell_def
      threshold5_digit_def t_carry_def decimal_double_bit_def nth_take nth_drop rev_nth edge split: if_splits)
qed

lemma aperture_physical_growing_right_window:
  assumes dec: "reflected_decimal w" and positive: "0 < base" "0 < width"
    and room: "base+width \<le> length w"
    and growing: "length (reflected_physical_word 2 w) = Suc (length w)"
  shows "take width (drop base (rev (reflected_physical_word 2 w))) =
    aperture_carry (w ! (base-1)) (w ! base) #
      take (width-1) (aperture_row (take width (drop base w)) 0 True)"
proof (rule nth_equalityI)
  show "length (take width (drop base (rev (reflected_physical_word 2 w)))) =
    length (aperture_carry (w ! (base-1)) (w ! base) #
      take (width-1) (aperture_row (take width (drop base w)) 0 True))"
    using room growing positive by (simp add: aperture_row_def)
next
  fix i assume i: "i < length (take width (drop base (rev (reflected_physical_word 2 w))))"
  have iw: "i < width" using i room growing by simp
  let ?n = "length w - (base+i)"
  have bound: "base+i < length w" using room iw by arith
  have ni: "?n < length w" "0 < ?n" using bound positive by arith+
  have inv: "length w - Suc ?n = base+i-1"
    "length w - Suc (?n-1) = base+i" using bound positive by arith+
  note digit = double_reverse_physical_interior_digit[OF dec ni(1)]
  have out: "?n < length (reflected_physical_word 2 w)" using ni growing by simp
  have exact: "reflected_physical_word 2 w ! ?n =
    (2 * w ! (base+i-1) + t_carry (w ! (base+i))) mod 10"
    using digit[OF out] ni inv by (simp add: rev_nth)
  show "take width (drop base (rev (reflected_physical_word 2 w))) ! i =
    (aperture_carry (w ! (base-1)) (w ! base) #
      take (width-1) (aperture_row (take width (drop base w)) 0 True)) ! i"
    using iw room growing positive inv exact
    by (cases i; simp add: aperture_row_def aperture_carry_def double_reverse_first_pass_cell_def
      threshold5_digit_def t_carry_def decimal_double_bit_def nth_take nth_drop rev_nth; auto)
qed

lemma aperture_growing_first_digit:
  "aperture_carry d inlet = 2*(d mod 5) + threshold5_digit inlet"
proof -
  have b: "threshold5_digit inlet < 2" by (simp add: threshold5_digit_def)
  have d: "d mod 5 < 5" by simp
  have small: "2*(d mod 5)+threshold5_digit inlet < 10" using b d by arith
  have reduce: "(2*d) mod 10 = 2*(d mod 5)"
    using mod_mult_mult1[of 2 d 5] by simp
  show ?thesis unfolding aperture_carry_def double_reverse_first_pass_cell_def
    by (subst mod_add_left_eq[symmetric], simp only: reduce, rule mod_less[OF small])
qed

lemma aperture_inlet_normalize:
  "aperture_row ds inlet direction =
    aperture_row ds (5*threshold5_digit inlet) direction"
  unfolding aperture_row_def aperture_carry_def double_reverse_first_pass_cell_def threshold5_digit_def
  by (cases "5 \<le> inlet") simp_all

text \<open>Given the two physical growth facts and the actual inlet digits,
the four-pass action returns the physical aperture and all four readouts.
The connection between the driver-derived second port and the first carry is
kept as an admission obligation.\<close>

lemma aperture_four_physical_compose:
  fixes w0 w1 w2 w3 w4 :: "nat list"
  assumes rows: "w1 = reflected_physical_word 2 w0" "w2 = reflected_physical_word 2 w1"
    "w3 = reflected_physical_word 2 w2" "w4 = reflected_physical_word 2 w3"
    and decimal: "reflected_decimal w0" "reflected_decimal w1"
      "reflected_decimal w2" "reflected_decimal w3"
    and positive: "0 < base" "0 < width"
    and room: "base+width \<le> length w0" "base+width < length w1"
      "base+width \<le> length w2" "base+width \<le> length w3"
      "base+width \<le> length w4"
    and sizes: "length w2 = length w1" "length w4 = Suc (length w3)"
  defines "ds \<equiv> take width (drop base (rev w0))"
    and "h \<equiv> take width (drop base w1)"
    and "y \<equiv> take width (drop base (rev w2))"
    and "v \<equiv> take width (drop base w3)"
    and "a \<equiv> threshold5_digit ((rev w0) ! (base-1))"
    and "b \<equiv> threshold5_digit (hd (take width (drop base w1)))"
    and "c \<equiv> threshold5_digit ((rev w2) ! (base-1))"
    and "d \<equiv> (w3 ! (base-1)) mod 5"
    and "exterior \<equiv> threshold5_digit (w1 ! (base+width))"
  shows "aperture_four ds (a,b,c,d) exterior =
    (take width (drop base (rev w4)), [hd ds,hd h,hd y,hd v])"
proof -
  have h: "h = aperture_row ds (5*a) False"
    using aperture_physical_left_window[OF decimal(1) positive(1) room(1)] room(2) rows(1)
    unfolding h_def ds_def a_def by (simp add: aperture_inlet_normalize[symmetric])
  have y: "y = aperture_row h (5*exterior) True"
    using aperture_physical_right_window[OF decimal(2) room(2)] sizes(1) rows(2)
    unfolding y_def h_def exterior_def by (simp add: aperture_inlet_normalize[symmetric])
  have v: "v = aperture_row y (5*c) False"
    using aperture_physical_left_window[OF decimal(3) positive(1) room(3)] room(4) rows(3)
    unfolding v_def y_def c_def by (simp add: aperture_inlet_normalize[symmetric])
  have len: "length ds = width" using room(1) unfolding ds_def by simp
  have vhead: "hd v = w3 ! base" using positive room(4) unfolding v_def by (simp add: hd_drop_conv_nth)
  have out_slice: "take width (drop base (rev w4)) =
    (2*d + threshold5_digit (hd v)) # take (length ds - 1) (aperture_row v 0 True)"
    using aperture_physical_growing_right_window[OF decimal(4) positive room(4)]
      sizes(2) rows(4) aperture_growing_first_digit[of "w3 ! (base-1)" "w3 ! base"] len vhead
    unfolding d_def v_def by simp
  show ?thesis unfolding aperture_four_def Let_def by (simp only: case_prod_conv h[symmetric] y[symmetric] v[symmetric] out_slice[symmetric])
qed

lemma seed196_physical_decimal:
  "reflected_decimal ((reflected_physical_word 2 ^^ t) [6,9,1])"
proof -
  have d: "reflected_decimal [6,9,1]" by simp
  have pad: "reflected_pad_equiv (reflected_me_word 2 t [1,9,6])
    (if even t then rev ((reflected_physical_word 2 ^^ t) [6,9,1])
      else (reflected_physical_word 2 ^^ t) [6,9,1])"
    using reflected_wave_padding_equiv[where m=2 and t=t, OF _ d] by simp
  show ?thesis using reflected_readout_pad_decimal[OF pad]
    by (cases "even t") (auto simp: list_all_iff)
qed

lemma seed196_four_physical_digit:
  assumes j: "j < 4" and positive: "0 < i"
    and input: "i < length ((reflected_physical_word 2 ^^ j) (seed196_152_row k))"
    and out_bound: "i < length ((reflected_physical_word 2 ^^ Suc j) (seed196_152_row k))"
  shows "((reflected_physical_word 2 ^^ Suc j) (seed196_152_row k)) ! i =
    (2 * (rev ((reflected_physical_word 2 ^^ j) (seed196_152_row k))) ! i +
      t_carry ((rev ((reflected_physical_word 2 ^^ j) (seed196_152_row k))) ! (i-1))) mod 10"
proof -
  have tick: "j + (3016 + 4*k) = 3016 + 4*k + j" by (rule add.commute)
  have decimal: "reflected_decimal ((reflected_physical_word 2 ^^ j) (seed196_152_row k))"
    unfolding seed196_152_row_def using seed196_physical_decimal[of "3016+4*k+j"]
    by (simp only: tick[symmetric] funpow_add comp_apply)
  show ?thesis using double_reverse_physical_interior_digit[OF decimal input] out_bound positive
    by (simp add: funpow_Suc_right)
qed

definition seed196_physical_driver :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "seed196_physical_driver block j = rail_digit True 151
    ((reflected_physical_word 2 ^^ (3016 + 4*block + j)) [6,9,1]) j"

definition seed196_physical_port :: "nat \<Rightarrow> nat \<times> nat \<times> nat \<times> nat" where
  "seed196_physical_port block =
    (threshold5_digit (seed196_physical_driver block 0),
      seed196_physical_driver block 2 mod 2,
      threshold5_digit (seed196_physical_driver block 2),
      seed196_physical_driver block 3 mod 5)"

lemma seed196_driver_source:
  "seed196_physical_driver block j = rail_digit False 151
    ((reflected_physical_word 2 ^^ (3016 + (4*block+j))) [6,9,1]) (11+(4*block+j))"
  unfolding seed196_physical_driver_def rail_digit_def by (simp add: add.assoc)

lemma seed196_driver_period96:
  "seed196_physical_driver (block+96) j = seed196_physical_driver block j"
proof -
  have tick: "3016 + (4*(block+96)+j) = 3016 + (4*block+j) + 384" by arith
  have phase: "11 + (4*(block+96)+j) = 11 + (4*block+j) + 384" by arith
  show ?thesis unfolding seed196_driver_source tick phase
    by (rule seed196_151_driver_384)
qed

lemma seed196_port_period96:
  "seed196_physical_port (block+96) = seed196_physical_port block"
  by (simp add: seed196_physical_port_def seed196_driver_period96)

text \<open>The physical rows grow in a four-tick pattern. The pattern is
checked against the birth sequence embedded in the seed-151 future theorem,
not inferred from finite replay.\<close>

definition seed196_four_birth_pattern :: "nat list \<Rightarrow> bool" where
  "seed196_four_birth_pattern bs \<longleftrightarrow> length bs = 384 \<and>
    (\<forall>i<96. (bs ! ((11+4*i) mod 384), bs ! ((12+4*i) mod 384),
      bs ! ((13+4*i) mod 384), bs ! ((14+4*i) mod 384)) = (1,0,0,1))"

fun four_birth_rows :: "nat list \<Rightarrow> bool" where
  "four_birth_rows [] = True"
| "four_birth_rows (a#b#c#d#rest) =
    (a=1 \<and> b=0 \<and> c=0 \<and> d=1 \<and> four_birth_rows rest)"
| "four_birth_rows _ = False"

lemma four_birth_index:
  assumes "four_birth_rows xs" "4*i+3 < length xs"
  shows "(xs ! (4*i),xs ! (4*i+1),xs ! (4*i+2),xs ! (4*i+3)) = (1,0,0,1)"
  using assms
proof (induction xs arbitrary: i rule: four_birth_rows.induct)
  case (2 a b c d rest)
  then show ?case by (cases i) (auto simp: numeral_eq_Suc)
qed auto

lemma four_birth_check:
  assumes len: "length bs = 384" and rows: "four_birth_rows (rotate 11 bs)"
  shows "seed196_four_birth_pattern bs"
proof (unfold seed196_four_birth_pattern_def, intro conjI allI impI)
  show "length bs = 384" by fact
next
  fix i :: nat assume "i < 96"
  then have room: "4*i+3 < length bs" using len by arith
  have index: "rotate 11 bs ! (4*i+j) = bs ! ((11+j+4*i) mod 384)" if "j \<le> 3" for j
  proof -
    have fit: "4*i+j < length bs" using room that by arith
    show ?thesis by (subst nth_rotate[OF fit]) (simp add: len add.commute add.left_commute add.assoc)
  qed
  have a0: "rotate 11 bs ! (4*i) = bs ! ((11+4*i) mod 384)" using index[of 0] by simp
  have a1: "rotate 11 bs ! (4*i+1) = bs ! ((12+4*i) mod 384)" using index[of 1] by simp
  have a2: "rotate 11 bs ! (4*i+2) = bs ! ((13+4*i) mod 384)" using index[of 2] by simp
  have a3: "rotate 11 bs ! (4*i+3) = bs ! ((14+4*i) mod 384)" using index[of 3] by simp
  have size: "4*i+3 < length (rotate 11 bs)" using room by (simp only: length_rotate)
  show "(bs ! ((11+4*i) mod 384), bs ! ((12+4*i) mod 384),
      bs ! ((13+4*i) mod 384), bs ! ((14+4*i) mod 384)) = (1,0,0,1)"
    using four_birth_index[OF rows size] by (simp only: a0 a1 a2 a3)
qed

local_setup \<open>fn lthy =>
  let
    fun find (Const (@{const_name sum_list}, _) $ xs) = SOME xs
      | find (a $ b) = (case find a of SOME x => SOME x | NONE => find b)
      | find (Abs (_, _, body)) = find body
      | find _ = NONE
    val bs = the (find (Thm.concl_of @{thm seed196_cut151_future}))
    val ctxt = Local_Theory.target_of lthy
    val target = HOLogic.mk_Trueprop (@{term seed196_four_birth_pattern} $ bs)
    val th = Goal.prove ctxt [] [] target
      (fn {context,...} => resolve_tac context [@{thm four_birth_check}] 1 THEN ALLGOALS (simp_tac (fold Simplifier.add_simp @{thms rotate_def eval_nat_numeral} context)))
    val _ = if null (Thm_Deps.all_oracles [th]) andalso not (Thm_Deps.has_skip_proof [th])
      then () else error "Untrusted birth pattern"
    val (_,result) = Local_Theory.note ((@{binding seed196_births_four_pattern}, []), [th]) lthy
  in result end
\<close>

ML \<open>
 val checked = @{thms reflected_trim_high_nth double_reverse_physical_interior_digit aperture_physical_left_window aperture_physical_right_window
   aperture_physical_growing_right_window aperture_growing_first_digit
   aperture_inlet_normalize aperture_four_physical_compose
   seed196_physical_decimal seed196_four_physical_digit seed196_births_four_pattern
   seed196_driver_source seed196_driver_period96 seed196_port_period96};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted physical refinement";
\<close>
end
