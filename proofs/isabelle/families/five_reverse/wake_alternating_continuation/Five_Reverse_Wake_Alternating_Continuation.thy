theory Five_Reverse_Wake_Alternating_Continuation
  imports Five_Reverse_Wake_Mover_Alternating.Five_Reverse_Wake_Mover_Alternating
    Five_Reverse_Physical_Interior_Readout.Five_Reverse_Wake_Mover_High_Source
begin

text \<open>A finite, source-issued residual gives a finite number of further
ordered supplier handoffs. Its two-cell loss is not a periodic return.\<close>

lemma five_mover_even_exhausts:
  "five_mover_residual_steps (five_mover_even r) (2*r+1) [3]"
proof (induction r)
  case 0
  have last: "five_mover_residual_steps (five_mover_even 0) (Suc 0) [3]"
    by (rule five_mover_residual_steps.more[OF five_mover_residual_step.terminal
          five_mover_residual_steps.zero])
  show ?case using last by simp
next
  case (Suc r)
  have odd: "five_mover_residual_steps (five_mover_odd r) (Suc (2*r+1)) [3]"
    by (rule five_mover_residual_steps.more[OF five_mover_residual_step.odd Suc.IH])
  have even: "five_mover_residual_steps (five_mover_even (Suc r))
      (Suc (Suc (2*r+1))) [3]"
    by (rule five_mover_residual_steps.more[OF five_mover_residual_step.even odd])
  show ?case using even by simp
qed

lemma five_mover_odd_exhausts:
  "five_mover_residual_steps (five_mover_odd r) (2*r+2) [3]"
proof -
  have "five_mover_residual_steps (five_mover_odd r) (Suc (2*r+1)) [3]"
    by (rule five_mover_residual_steps.more[OF five_mover_residual_step.odd
          five_mover_even_exhausts])
  then show ?thesis by simp
qed

lemma five_mover_residual_prefix:
  assumes chain: "five_mover_residual_steps q n q'" and bound: "j \<le> n"
  shows "\<exists>q''. five_mover_residual_steps q j q''"
  using chain bound
proof (induction arbitrary: j rule: five_mover_residual_steps.induct)
  case (zero q)
  have "j = 0" using zero.prems by simp
  then show ?case by (metis five_mover_residual_steps.zero)
next
  case (more q q' n q'')
  show ?case
  proof (cases j)
    case 0
    then show ?thesis using five_mover_residual_steps.zero by blast
  next
    case (Suc z)
    have "z \<le> n" using more.prems Suc by simp
    then obtain x where prefix: "five_mover_residual_steps q' z x"
      using more.IH by blast
    have "five_mover_residual_steps q (Suc z) x"
      by (rule five_mover_residual_steps.more[OF more.hyps(1) prefix])
    then show ?thesis using Suc by blast
  qed
qed

corollary five_mover_even_covers:
  assumes "n \<le> 2*r+1"
  shows "\<exists>q. five_mover_residual_steps (five_mover_even r) n q"
  by (rule five_mover_residual_prefix[OF five_mover_even_exhausts assms])

corollary five_mover_odd_covers:
  assumes "n \<le> 2*r+2"
  shows "\<exists>q. five_mover_residual_steps (five_mover_odd r) n q"
  by (rule five_mover_residual_prefix[OF five_mover_odd_exhausts assms])

lemma five_mover_residual_extents:
  "length (five_mover_even r) = 2*(2*r+1)+1"
  "length (five_mover_odd r) = 2*(2*r+2)+1"
  by (simp_all add: five_mover_even_def five_mover_odd_def algebra_simps)

lemma five_mover_residual_step_physical:
  fixes w suffix q q' :: "nat list" and p k h m :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ q @ suffix"
    and transition: "five_mover_residual_step q q'"
  shows "\<exists>tail. five_point_two_word w =
    five_wake_issued ((p+1) mod 6) (k+(if p=5 then 1 else 0)) h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ q' @ tail"
proof -
  obtain a b where scan: "five_wake_scan 7 0 q = ([7,0] @ q',(a,b))"
    and last: "last q' \<noteq> 0"
    using five_mover_residual_scan[OF transition] by blast
  have nonempty: "[7,0] @ q' \<noteq> []" by simp
  have visible: "last ([7,0] @ q') \<noteq> 0"
    using last five_mover_residual_step_length(2)[OF transition] by simp
  obtain tail where step: "five_point_two_word w =
    five_wake_issued ((p+1) mod 6) (k+(if p=5 then 1 else 0)) h @
      concat (replicate m five_wake_clear_supplier) @ [2,9] @ ([7,0] @ q') @ tail"
    using five_wake_supplier_scanned_extension[OF phase dec clear source scan nonempty visible]
    by blast
  show ?thesis
    apply (rule exI[where x=tail])
    apply (subst five_wake_supplier_tail)
    using step by (simp only: five_wake_clear_supplier_def append_assoc append.simps)
qed

theorem five_mover_residual_physical_chain:
  fixes w suffix q q' :: "nat list" and p k h m n :: nat
  assumes chain: "five_mover_residual_steps q n q'"
    and phase: "p < 6" and dec: "reflected_decimal w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ q @ suffix"
  shows "\<exists>tail. (five_point_two_word ^^ n) w =
    five_wake_issued ((p+n) mod 6) (k+(p+n) div 6) h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ q' @ tail"
  using chain phase dec clear source
proof (induction arbitrary: w p k suffix rule: five_mover_residual_steps.induct)
  case (zero q)
  then show ?case by simp
next
  case (more q q' n q'')
  let ?phase = "(p+1) mod 6"
  let ?clock = "k+(if p=5 then 1 else 0)"
  have next_phase: "?phase < 6" by simp
  have next_dec: "reflected_decimal (five_point_two_word w)"
    by (rule five_point_two_decimal[OF more.prems(2)])
  obtain mid where first: "five_point_two_word w =
    five_wake_issued ?phase ?clock h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ q' @ mid"
    using five_mover_residual_step_physical[OF more.prems(1-4) more.hyps(1)] by blast
  obtain tail where rest: "(five_point_two_word ^^ n) (five_point_two_word w) =
    five_wake_issued ((?phase+n) mod 6) (?clock+(?phase+n) div 6) h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ q'' @ tail"
    using more.IH[OF next_phase next_dec more.prems(3) first] by blast
  have alignment: "p + Suc n = (p+1)+n" by simp
  have phase_eq: "(?phase+n) mod 6 = (p+Suc n) mod 6"
    by (simp only: alignment mod_add_left_eq)
  have clock_eq: "?clock+(?phase+n) div 6 = k+(p+Suc n) div 6"
  proof (cases "p = 5")
    case True
    have phase_zero: "?phase = 0" using True by simp
    have clock_one: "?clock = k+1" using True by simp
    have sum_six: "p + Suc n = 6+n" using True by simp
    have div_six: "(6+n) div 6 = n div 6+1"
      by (rule div_add_self1) simp
    have carry: "(p+Suc n) div 6 = n div 6+1"
      by (simp only: sum_six div_six)
    have lhs: "?clock+(?phase+n) div 6 = (k+1)+n div 6"
      by (simp only: phase_zero clock_one add.left_neutral)
    have rhs: "k+(p+Suc n) div 6 = k+(n div 6+1)"
      by (simp only: carry)
    show ?thesis using lhs rhs by (simp only: add.assoc add.commute add.left_commute)
  next
    case False
    have below: "p+1 < 6" using more.prems(1) False by arith
    have phase_small: "?phase = p+1" by (rule mod_less[OF below])
    have clock_same: "?clock = k" using False by simp
    show ?thesis by (simp only: clock_same phase_small alignment)
  qed
  have iterate_step: "(five_point_two_word ^^ Suc n) w =
      (five_point_two_word ^^ n) (five_point_two_word w)"
    by (simp only: funpow_Suc_right comp_apply)
  show ?case
    apply (rule exI[where x=tail])
    using rest by (simp only: iterate_step phase_eq clock_eq)
qed

lemma five_mover_post_six_source:
  fixes w suffix :: "nat list" and h m :: nat
  assumes dec: "reflected_decimal w" and clear: "1 \<le> h" and count: "6 \<le> m"
    and source: "w = five_wake_issued 0 0 h @
      concat (replicate m five_wake_clear_supplier) @ suffix"
  shows "\<exists>tail. (five_point_two_word ^^ 6) w =
      five_wake_issued 0 1 h @ concat (replicate (m-6) five_wake_clear_supplier) @ tail"
    "length (five_wake_issued 0 1 h @ concat (replicate (m-6) five_wake_clear_supplier)) =
      17 + (2*h+1) + 4*(m-6)"
proof -
  have phase: "(0::nat) < 6" by simp
  obtain tail where tail: "(five_point_two_word ^^ 6) w =
      five_wake_issued ((0+6) mod 6) (0+(0+6) div 6) h @
        concat (replicate (m-6) five_wake_clear_supplier) @ tail"
    using five_wake_supplied_physical_horizon[OF phase dec clear source count] by blast
  show "\<exists>tail. (five_point_two_word ^^ 6) w =
      five_wake_issued 0 1 h @ concat (replicate (m-6) five_wake_clear_supplier) @ tail"
    using tail by simp
  have size: "length (concat (replicate n five_wake_clear_supplier)) = 4*n" for n
    by (induction n) (simp_all add: five_wake_clear_supplier_def)
  show "length (five_wake_issued 0 1 h @ concat (replicate (m-6) five_wake_clear_supplier)) =
      17 + (2*h+1) + 4*(m-6)"
    by (simp add: five_wake_issued_def five_wake_edge_def five_wake_word_def
      five_wake_A_def five_wake_L_def size)
qed

lemma five_mover_six_pairs_physical_clock:
  "(five_point_two_word ^^ 6) w = (reflected_physical_word 5 ^^ 12) w"
proof -
  have pair: "five_point_two_word = (reflected_physical_word 5 ^^ 2)"
    by (rule ext) (simp only: five_point_two_word_def numeral_2_eq_2 funpow.simps comp_apply id_apply)
  show ?thesis by (simp only: pair funpow_mult; simp)
qed

lemma five_mover_bounded_padded_band:
  fixes word :: "nat list" and start count :: nat
  assumes bound: "start+count \<le> length word"
  shows "map (\<lambda>i. reflected_padded_source word (start+i)) [0..<count] =
    take count (drop start word)"
proof (rule nth_equalityI)
  show "length (map (\<lambda>i. reflected_padded_source word (start+i)) [0..<count]) =
      length (take count (drop start word))"
    using bound by simp
next
  fix i
  assume index: "i < length (map (\<lambda>i. reflected_padded_source word (start+i)) [0..<count])"
  have within: "i < count" using index by simp
  have physical: "start+i < length word" using bound within by arith
  show "map (\<lambda>i. reflected_padded_source word (start+i)) [0..<count] ! i =
      take count (drop start word) ! i"
    using within physical by (simp add: reflected_padded_source_def nth_take nth_drop)
qed

text \<open>The band's clock is the physical six-pair successor, and its
coordinate is the end of the already proved retained prefix. The width bound
prevents a zero-padded read from supplying fictitious exterior cells.\<close>

theorem five_mover_post_six_acquired_band:
  fixes w initial_tail q :: "nat list" and h m :: nat
  assumes dec: "reflected_decimal w" and clear: "1 \<le> h" and count: "6 \<le> m"
    and source: "w = five_wake_issued 0 0 h @
      concat (replicate m five_wake_clear_supplier) @ initial_tail"
    and width: "17+(2*h+1)+4*(m-6) +
      length (concat (replicate 6 five_wake_clear_supplier) @ q) \<le>
        length ((five_point_two_word ^^ 6) w)"
    and band: "map (\<lambda>i. reflected_padded_source ((five_point_two_word ^^ 6) w)
      (17+(2*h+1)+4*(m-6)+i))
      [0..<length (concat (replicate 6 five_wake_clear_supplier) @ q)] =
        concat (replicate 6 five_wake_clear_supplier) @ q"
  shows "\<exists>suffix. (five_point_two_word ^^ 6) w = five_wake_issued 0 1 h @
      concat (replicate (m-6) five_wake_clear_supplier) @
      concat (replicate 6 five_wake_clear_supplier) @ q @ suffix"
proof -
  let ?v = "(five_point_two_word ^^ 6) w"
  let ?prefix = "five_wake_issued 0 1 h @ concat (replicate (m-6) five_wake_clear_supplier)"
  let ?demand = "concat (replicate 6 five_wake_clear_supplier) @ q"
  let ?start = "17+(2*h+1)+4*(m-6)"
  obtain tail where prefix_right: "?v = five_wake_issued 0 1 h @
      concat (replicate (m-6) five_wake_clear_supplier) @ tail"
    using five_mover_post_six_source(1)[OF dec clear count source] by blast
  have prefix: "?v = ?prefix @ tail"
    using prefix_right by (simp only: append_assoc)
  have offset: "length ?prefix = ?start"
    by (rule five_mover_post_six_source(2)[OF dec clear count source])
  have crop: "take (length ?demand) (drop ?start ?v) = ?demand"
    using five_mover_bounded_padded_band[OF width] band by simp
  have from_tail: "take (length ?demand) tail = ?demand"
    using crop prefix offset by simp
  have tail: "tail = ?demand @ drop (length ?demand) tail"
    using from_tail by (metis append_take_drop_id)
  show ?thesis using prefix tail by (auto simp only: append_assoc)
qed

text \<open>The following source equation is the result that must be supplied by
an authenticated post-six read. It is not inferred from the initial low
prefix or from the width bound.\<close>

theorem five_mover_acquired_six_continuation:
  fixes w suffix initial_tail q0 q :: "nat list" and h m n d b period :: nat
    and G :: "int \<Rightarrow> nat" and j :: int
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and clear: "1 \<le> h" and count: "6 \<le> m"
    and source: "w = five_wake_issued 0 0 h @
      concat (replicate m five_wake_clear_supplier) @ initial_tail"
    and acquired: "(five_point_two_word ^^ 6) w = five_wake_issued 0 1 h @
      concat (replicate (m-6) five_wake_clear_supplier) @
      concat (replicate 6 five_wake_clear_supplier) @ q0 @ suffix"
    and chain: "five_mover_residual_steps q0 n q"
    and exterior: "\<And>x. x < 0 \<Longrightarrow> G x = 0"
    and size: "2 \<le> d"
    and initial: "\<And>x. 0 \<le> x \<Longrightarrow> x < int (d+2*(6+n)) \<Longrightarrow>
      five_high_physical_face w x = G x"
    and period_positive: "0 < period"
    and periodic: "\<And>x. int b \<le> x \<Longrightarrow> G (x+int period) = G x"
    and checked: "\<And>i. i < max b (five_wake_grammar_frontier G b 6)+period \<Longrightarrow>
      (five_wake_grammar_step ^^ 6) G (int i) = G (int i)"
    and low: "0 \<le> j" and high: "j < int d"
  shows "\<exists>tail. (five_point_two_word ^^ (6+n)) w =
      five_wake_issued (n mod 6) (1+n div 6) h @
      concat (replicate m five_wake_clear_supplier) @ q @ tail"
    "five_high_physical_face ((five_point_two_word ^^ (6+n)) w) j =
      five_high_physical_face ((five_point_two_word ^^ n) w) j"
proof -
  let ?v = "(five_point_two_word ^^ 6) w"
  have split: "m-6+6 = m" using count by arith
  have combined: "concat (replicate (m-6) five_wake_clear_supplier) @
      concat (replicate 6 five_wake_clear_supplier) =
      concat (replicate m five_wake_clear_supplier)"
    by (simp only: concat_append[symmetric] replicate_add[symmetric] split)
  have positive: "0 < m" using count by arith
  have blocks: "Suc (m-1) = m" using positive by simp
  have actual: "?v = five_wake_issued 0 1 h @
      concat (replicate (Suc (m-1)) five_wake_clear_supplier) @ q0 @ suffix"
    using acquired combined blocks by (metis append_assoc)
  have phase: "(0::nat) < 6" by simp
  have dec6: "reflected_decimal ?v" by (rule five_wake_iterated_pair_decimal[OF dec])
  obtain tail where later: "(five_point_two_word ^^ n) ?v =
      five_wake_issued ((0+n) mod 6) (1+(0+n) div 6) h @
      concat (replicate (Suc (m-1)) five_wake_clear_supplier) @ q @ tail"
    using five_mover_residual_physical_chain[OF chain phase dec6 clear actual] by blast
  have commute: "6+n = n+6" by simp
  have iterate: "(five_point_two_word ^^ (6+n)) w = (five_point_two_word ^^ n) ?v"
    by (simp only: commute funpow_add comp_apply)
  show "\<exists>tail. (five_point_two_word ^^ (6+n)) w =
      five_wake_issued (n mod 6) (1+n div 6) h @
      concat (replicate m five_wake_clear_supplier) @ q @ tail"
    using later by (simp only: iterate add_0 blocks; blast)
  have issued: "w = five_wake_issued 0 0 h @
      (concat (replicate m five_wake_clear_supplier) @ initial_tail)"
    using source by (simp only: append_assoc)
  have border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
    using five_wake_issued_border_trim[OF phase issued] by blast
  have image: "five_point_image (decimal_lsd_value w)"
    by (rule five_wake_border_image[OF dec border])
  have short: "five_high_physical_face w x = G x"
    if "0 \<le> x" "x < int (d+2*n)" for x :: int
  proof -
    have bound: "x < int (d+2*(6+n))" using that(2) by simp
    show ?thesis by (rule initial[OF that(1) bound])
  qed
  have first: "five_high_physical_face ((five_point_two_word ^^ n) w) j =
      (five_wake_grammar_step ^^ n) G j"
    by (rule five_wake_image_grammar_tight_cone[OF dec canonical image exterior size short low high])
  have second: "five_high_physical_face ((five_point_two_word ^^ (6+n)) w) j =
      (five_wake_grammar_step ^^ (6+n)) G j"
    by (rule five_wake_image_grammar_tight_cone[OF dec canonical image exterior size initial low high])
  have returns: "(five_wake_grammar_step ^^ 6) G = G"
    by (rule five_wake_grammar_checked_return[OF period_positive exterior periodic checked])
  have equal: "(five_wake_grammar_step ^^ (6+n)) G = (five_wake_grammar_step ^^ n) G"
    using returns by (simp only: commute funpow_add comp_apply)
  show "five_high_physical_face ((five_point_two_word ^^ (6+n)) w) j =
      five_high_physical_face ((five_point_two_word ^^ n) w) j"
    using first second equal by simp
qed

ML \<open>
  val checked = @{thms five_mover_even_exhausts five_mover_odd_exhausts five_mover_residual_prefix
    five_mover_even_covers five_mover_odd_covers five_mover_residual_extents
    five_mover_residual_step_physical
    five_mover_residual_physical_chain five_mover_post_six_source
    five_mover_six_pairs_physical_clock five_mover_bounded_padded_band
    five_mover_post_six_acquired_band
    five_mover_acquired_six_continuation};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted alternating continuation";
\<close>

end
