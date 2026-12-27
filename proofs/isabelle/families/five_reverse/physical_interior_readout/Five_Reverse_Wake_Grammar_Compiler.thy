theory Five_Reverse_Wake_Grammar_Compiler
  imports Five_Reverse_Wake_Grammar_Halo
begin

text \<open>A finite prefix and nonempty cycle encode an ordered high-face
grammar. Negative indices are the physical zero exterior. This representation
is a source-independent grammar, not a claim of further physical cells.\<close>

definition five_wake_grammar_cell :: "nat list \<Rightarrow> nat list \<Rightarrow> int \<Rightarrow> nat" where
  "five_wake_grammar_cell prefix cycle x =
    (if x < 0 then 0 else if nat x < length prefix then prefix ! nat x
      else cycle ! ((nat x - length prefix) mod length cycle))"

lemma five_wake_grammar_cell_period:
  fixes prefix cycle :: "nat list" and x :: int
  assumes bound: "int (length prefix) \<le> x"
  shows "five_wake_grammar_cell prefix cycle (x+int (length cycle)) =
    five_wake_grammar_cell prefix cycle x"
proof -
  have nonneg: "0 \<le> x" using bound by simp
  have nbound: "length prefix \<le> nat x"
    using nat_mono[OF bound] by simp
  have shifted_nonneg: "\<not> x+int (length cycle) < 0" using nonneg by simp
  have shifted_nat: "nat (x+int (length cycle)) = nat x + length cycle"
    using nonneg by (simp add: nat_add_distrib)
  have diff: "nat x + length cycle - length prefix =
      (nat x - length prefix) + length cycle" using nbound by arith
  show ?thesis using nonneg nbound shifted_nonneg
    by (simp only: five_wake_grammar_cell_def shifted_nat diff mod_add_self2; simp)
qed

definition five_wake_grammar_emit :: "(nat list \<times> nat list) \<Rightarrow> (nat list \<times> nat list)" where
  "five_wake_grammar_emit S =
    (let G = five_wake_grammar_cell (fst S) (snd S);
         output = five_wake_grammar_step G;
         b = five_wake_grammar_boundary (length (fst S)) G;
         p = length (snd S)
     in (map (\<lambda>i. output (int i)) [0..<b],
         map (\<lambda>i. output (int i)) [b..<b+p]))"

lemma five_wake_grammar_emit_lengths:
  "length (fst (five_wake_grammar_emit S)) =
    five_wake_grammar_boundary (length (fst S))
      (five_wake_grammar_cell (fst S) (snd S))"
  "length (snd (five_wake_grammar_emit S)) = length (snd S)"
  by (simp_all add: five_wake_grammar_emit_def Let_def)

text \<open>The finite compiler's output equals the entire normalized
ordered step because both are periodic beyond the issued boundary and
agree over that boundary plus one cycle.\<close>

lemma five_wake_grammar_emit_exact:
  assumes cycle: "snd S \<noteq> []"
  shows "five_wake_grammar_cell (fst (five_wake_grammar_emit S))
      (snd (five_wake_grammar_emit S)) =
    five_wake_grammar_step (five_wake_grammar_cell (fst S) (snd S))"
proof -
  let ?G = "five_wake_grammar_cell (fst S) (snd S)"
  let ?F = "five_wake_grammar_step ?G"
  let ?b = "five_wake_grammar_boundary (length (fst S)) ?G"
  let ?p = "length (snd S)"
  let ?prefix = "fst (five_wake_grammar_emit S)"
  let ?cycle = "snd (five_wake_grammar_emit S)"
  let ?encoded = "five_wake_grammar_cell ?prefix ?cycle"
  have positive: "0 < ?p" using cycle by simp
  have prefix_len: "length ?prefix = ?b" and cycle_len: "length ?cycle = ?p"
    by (simp_all only: five_wake_grammar_emit_lengths)
  have original_period: "?G (x+int ?p) = ?G x" if "int (length (fst S)) \<le> x" for x
    by (rule five_wake_grammar_cell_period
      [where prefix="fst S" and cycle="snd S" and x=x, OF that])
  have out_period: "?F (x+int ?p) = ?F x" if "int ?b \<le> x" for x
    by (rule five_wake_grammar_period_step
      [where G="?G" and b="length (fst S)" and p="?p" and j=x,
        OF original_period that])
  have encoded_period: "?encoded (x+int ?p) = ?encoded x" if "int ?b \<le> x" for x
  proof -
    have bound: "int (length ?prefix) \<le> x" using that by (simp only: prefix_len)
    note period = five_wake_grammar_cell_period
      [where prefix="?prefix" and cycle="?cycle" and x=x, OF bound]
    show ?thesis using period by (simp only: cycle_len)
  qed
  have checked: "?F (int i) = ?encoded (int i)" if "i < ?b+?p" for i :: nat
  proof (cases "i < ?b")
    case True
    then show ?thesis
      by (simp add: five_wake_grammar_cell_def five_wake_grammar_emit_def Let_def)
  next
    case False
    have lower: "?b \<le> i" using False by simp
    have offset: "i-?b < ?p" using that lower by arith
    show ?thesis using lower offset positive
      by (simp add: five_wake_grammar_cell_def five_wake_grammar_emit_def Let_def mod_less)
  qed
  show ?thesis
  proof (rule ext)
    fix x :: int
    show "?encoded x = ?F x"
    proof (cases "x < 0")
      case True
      then show ?thesis by (simp add: five_wake_grammar_cell_def five_wake_grammar_step_def)
    next
      case False
      have nonnegative: "0 \<le> x" using False by arith
      note equal = five_wake_periodic_checked_prefix
        [where F="?F" and G="?encoded" and b="?b" and p="?p" and i="nat x",
          OF positive out_period encoded_period checked]
      show ?thesis using equal nonnegative by simp
    qed
  qed
qed

lemma five_wake_grammar_emit_iterate:
  assumes cycle: "snd S \<noteq> []"
  shows "five_wake_grammar_cell (fst ((five_wake_grammar_emit ^^ n) S))
      (snd ((five_wake_grammar_emit ^^ n) S)) =
    (five_wake_grammar_step ^^ n) (five_wake_grammar_cell (fst S) (snd S))"
    "length (snd ((five_wake_grammar_emit ^^ n) S)) = length (snd S)"
    "length (fst ((five_wake_grammar_emit ^^ n) S)) =
      five_wake_grammar_frontier (five_wake_grammar_cell (fst S) (snd S)) (length (fst S)) n"
proof -
  have all: "five_wake_grammar_cell (fst ((five_wake_grammar_emit ^^ q) S))
        (snd ((five_wake_grammar_emit ^^ q) S)) =
      (five_wake_grammar_step ^^ q) (five_wake_grammar_cell (fst S) (snd S)) \<and>
      length (snd ((five_wake_grammar_emit ^^ q) S)) = length (snd S) \<and>
      length (fst ((five_wake_grammar_emit ^^ q) S)) =
        five_wake_grammar_frontier (five_wake_grammar_cell (fst S) (snd S)) (length (fst S)) q"
    for q
  proof (induction q)
    case 0
    then show ?case by simp
  next
    case (Suc q)
    let ?current = "(five_wake_grammar_emit ^^ q) S"
    have cell_eq: "five_wake_grammar_cell (fst ?current) (snd ?current) =
        (five_wake_grammar_step ^^ q) (five_wake_grammar_cell (fst S) (snd S))"
      and period: "length (snd ?current) = length (snd S)"
      and boundary: "length (fst ?current) =
        five_wake_grammar_frontier (five_wake_grammar_cell (fst S) (snd S)) (length (fst S)) q"
      using Suc.IH by blast+
    have nonempty: "snd ?current \<noteq> []" using period cycle by auto
    note exact = five_wake_grammar_emit_exact[OF nonempty]
    note lengths = five_wake_grammar_emit_lengths[of ?current]
    show ?case using exact lengths cell_eq period boundary
      by (simp only: funpow.simps comp_apply five_wake_grammar_frontier.simps; blast)
  qed
  show "five_wake_grammar_cell (fst ((five_wake_grammar_emit ^^ n) S))
      (snd ((five_wake_grammar_emit ^^ n) S)) =
    (five_wake_grammar_step ^^ n) (five_wake_grammar_cell (fst S) (snd S))"
    using all by blast
  show "length (snd ((five_wake_grammar_emit ^^ n) S)) = length (snd S)"
    using all by blast
  show "length (fst ((five_wake_grammar_emit ^^ n) S)) =
      five_wake_grammar_frontier (five_wake_grammar_cell (fst S) (snd S)) (length (fst S)) n"
    using all by blast
qed

corollary five_wake_grammar_emit_checked_return:
  fixes S :: "nat list \<times> nat list"
  assumes cycle: "snd S \<noteq> []"
    and checked: "\<And>i. i < max (length (fst S))
      (length (fst ((five_wake_grammar_emit ^^ 6) S))) + length (snd S) \<Longrightarrow>
      five_wake_grammar_cell (fst ((five_wake_grammar_emit ^^ 6) S))
        (snd ((five_wake_grammar_emit ^^ 6) S)) (int i) =
      five_wake_grammar_cell (fst S) (snd S) (int i)"
  shows "(five_wake_grammar_step ^^ 6) (five_wake_grammar_cell (fst S) (snd S)) =
    five_wake_grammar_cell (fst S) (snd S)"
proof -
  let ?G = "five_wake_grammar_cell (fst S) (snd S)"
  have positive: "0 < length (snd S)" using cycle by simp
  have exterior: "?G x = 0" if "x < 0" for x using that by (simp add: five_wake_grammar_cell_def)
  have periodic: "?G (x+int (length (snd S))) = ?G x"
    if "int (length (fst S)) \<le> x" for x
    by (rule five_wake_grammar_cell_period
      [where prefix="fst S" and cycle="snd S" and x=x, OF that])
  note representation = five_wake_grammar_emit_iterate[OF cycle, where n=6]
  have finite: "(five_wake_grammar_step ^^ 6) ?G (int i) = ?G (int i)"
    if "i < max (length (fst S)) (five_wake_grammar_frontier ?G (length (fst S)) 6) +
      length (snd S)" for i
    using checked[of i] that representation(1,3) by simp
  show ?thesis by (rule five_wake_grammar_checked_return
    [where G="?G" and b="length (fst S)" and p="length (snd S)",
      OF positive exterior periodic finite])
qed

text \<open>The finite period returned from the anchored source prefix is
compiled by the same six normalized ordered actions. The checked finite
return then discharges the physical reissue guard without asserting an
uninspected physical tail.\<close>

corollary five_wake_compiled_anchored_physical_return:
  fixes w suffix xs :: "nat list" and a k T p :: nat
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k (6+T) @ suffix"
    and width: "2*T+16 \<le> length w"
    and actual: "take (2*T+16) (rev w) = a # xs"
    and positive: "0 < p" and repeats: "2*p \<le> length xs"
    and shift: "\<And>j. j+p < length xs \<Longrightarrow> xs ! j = xs ! (j+p)"
    and checked: "\<And>i. i < max 1
      (length (fst ((five_wake_grammar_emit ^^ 6) ([a],take p xs)))) + p \<Longrightarrow>
      five_wake_grammar_cell (fst ((five_wake_grammar_emit ^^ 6) ([a],take p xs)))
        (snd ((five_wake_grammar_emit ^^ 6) ([a],take p xs))) (int i) =
      five_wake_grammar_cell [a] (take p xs) (int i)"
  shows "4+2*T \<le> length ((five_point_two_word ^^ 6) w)"
    "int (length ((five_point_two_word ^^ 6) w)) = int (length w) + 12 - 4 -
      (\<Sum>i<6. int (five_high_face_trim
        ((five_wake_grammar_step ^^ i) (five_wake_grammar_cell [a] (take p xs)))))"
    "take (4+2*T) (rev w) = take (4+2*T) (rev ((five_point_two_word ^^ 6) w))"
    "\<exists>rest. (five_point_two_word ^^ 6) w = five_wake_issued 0 (Suc k) T @ rest"
proof -
  let ?S = "([a],take p xs)"
  let ?G = "five_wake_grammar_cell [a] (take p xs)"
  have plen: "length (take p xs) = p" using repeats by simp
  have cycle: "snd ?S \<noteq> []" using positive repeats by (cases xs) auto
  have exterior: "?G x = 0" if "x < 0" for x using that by (simp add: five_wake_grammar_cell_def)
  have first: "?G 0 = a" by (simp add: five_wake_grammar_cell_def)
  have position: "nat (1 + int j) - Suc 0 = j" for j :: nat by arith
  have tail: "?G (int (Suc j)) = xs ! (j mod p)" for j :: nat
    using positive plen
    by (simp add: five_wake_grammar_cell_def nth_take mod_less position)
  have finite: "five_wake_grammar_cell (fst ((five_wake_grammar_emit ^^ 6) ?S))
      (snd ((five_wake_grammar_emit ^^ 6) ?S)) (int i) = five_wake_grammar_cell (fst ?S) (snd ?S) (int i)"
    if "i < max (length (fst ?S)) (length (fst ((five_wake_grammar_emit ^^ 6) ?S))) +
      length (snd ?S)" for i
    using checked[of i] that plen by simp
  have returns: "(five_wake_grammar_step ^^ 6) ?G = ?G"
    using five_wake_grammar_emit_checked_return[where S="?S", OF cycle finite] by simp
  have checked': "(five_wake_grammar_step ^^ 6) ?G (int i) = ?G (int i)"
    if "i < max 1 (five_wake_grammar_frontier ?G 1 6)+p" for i
    using returns by simp
  note physical = five_wake_anchored_physical_return_guard
    [where w=w and suffix=suffix and k=k and T=T and xs=xs and a=a and p=p and G="?G",
      OF dec canonical source exterior width actual positive repeats shift first tail checked']
  show "4+2*T \<le> length ((five_point_two_word ^^ 6) w)" by (rule physical(1); assumption)
  show "int (length ((five_point_two_word ^^ 6) w)) = int (length w) + 12 - 4 -
      (\<Sum>i<6. int (five_high_face_trim ((five_wake_grammar_step ^^ i) ?G)))"
    by (rule physical(2); assumption)
  show "take (4+2*T) (rev w) = take (4+2*T) (rev ((five_point_two_word ^^ 6) w))"
    by (rule physical(3); assumption)
  show "\<exists>rest. (five_point_two_word ^^ 6) w = five_wake_issued 0 (Suc k) T @ rest"
    by (rule physical(4); assumption)
qed

text \<open>The checked grammar return feeds the existing ordered physical
port and prefix-effect owners. The ledger contains the two chronological
width displacements per pair, and covers only the funded phases.\<close>

corollary five_wake_compiled_funded_guard:
  fixes w suffix xs :: "nat list" and a k T p :: nat
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k (6+T) @ suffix"
    and width: "2*T+16 \<le> length w"
    and actual: "take (2*T+16) (rev w) = a # xs"
    and positive: "0 < p" and repeats: "2*p \<le> length xs"
    and shift: "\<And>j. j+p < length xs \<Longrightarrow> xs ! j = xs ! (j+p)"
    and checked: "\<And>i. i < max 1
      (length (fst ((five_wake_grammar_emit ^^ 6) ([a],take p xs)))) + p \<Longrightarrow>
      five_wake_grammar_cell (fst ((five_wake_grammar_emit ^^ 6) ([a],take p xs)))
        (snd ((five_wake_grammar_emit ^^ 6) ([a],take p xs))) (int i) =
      five_wake_grammar_cell [a] (take p xs) (int i)"
  shows "int (length ((five_point_two_word ^^ 6) w)) = int (length w) + 12 - 4 -
      (\<Sum>i<6. int (five_high_face_trim
        ((five_wake_grammar_step ^^ i) (five_wake_grammar_cell [a] (take p xs)))))"
    "\<And>n. n < T \<Longrightarrow>
      (let u = (five_point_two_word ^^ n) w;
           v = (five_point_two_word ^^ n) ((five_point_two_word ^^ 6) w)
       in (reflected_padded_source u 0, reflected_padded_source u 1,
           five_high_face_trim (five_high_physical_face u),
           five_high_face_step (five_high_physical_face u) 0,
           five_high_face_step (five_high_physical_face u) 1,
           five_wake_tick_channels u) =
          (reflected_padded_source v 0, reflected_padded_source v 1,
           five_high_face_trim (five_high_physical_face v),
           five_high_face_step (five_high_physical_face v) 0,
           five_high_face_step (five_high_physical_face v) 1,
           five_wake_tick_channels v))"
    "blank_ledger_word id (concat (map (\<lambda>n. take 2
      (five_wake_tick_channels ((five_point_two_word ^^ n) w))) [0..<min 6 T])) =
     blank_ledger_word id (concat (map (\<lambda>n. take 2
      (five_wake_tick_channels ((five_point_two_word ^^ n)
        ((five_point_two_word ^^ 6) w)))) [0..<min 6 T]))"
    "\<And>n. n \<le> T \<Longrightarrow> 0 \<le> int (2*T+1) - 1 +
      blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
proof -
  let ?v = "(five_point_two_word ^^ 6) w"
  have physical: "4+2*T \<le> length ?v"
    "int (length ?v) = int (length w) + 12 - 4 -
      (\<Sum>i<6. int (five_high_face_trim
        ((five_wake_grammar_step ^^ i) (five_wake_grammar_cell [a] (take p xs)))))"
    "take (4+2*T) (rev w) = take (4+2*T) (rev ?v)"
    by (rule five_wake_compiled_anchored_physical_return(1-3)
      [OF dec canonical source width actual positive repeats shift checked]; assumption)+
  have initial_width: "4+2*T \<le> length w" using width by arith
  have response: "reflected_padded_source ((five_point_two_word ^^ n) w) 0 =
        reflected_padded_source ((five_point_two_word ^^ n) ?v) 0"
    "reflected_padded_source ((five_point_two_word ^^ n) w) 1 =
        reflected_padded_source ((five_point_two_word ^^ n) ?v) 1"
    "five_high_face_trim (five_high_physical_face ((five_point_two_word ^^ n) w)) =
        five_high_face_trim (five_high_physical_face ((five_point_two_word ^^ n) ?v))"
    "five_high_face_step (five_high_physical_face ((five_point_two_word ^^ n) w)) 0 =
        five_high_face_step (five_high_physical_face ((five_point_two_word ^^ n) ?v)) 0"
    "five_high_face_step (five_high_physical_face ((five_point_two_word ^^ n) w)) 1 =
        five_high_face_step (five_high_physical_face ((five_point_two_word ^^ n) ?v)) 1"
    "five_wake_tick_channels ((five_point_two_word ^^ n) w) =
        five_wake_tick_channels ((five_point_two_word ^^ n) ?v)"
    if "n < T" for n
    using five_wake_funded_ordered_port_response
      [where n=n,
        OF dec canonical source that initial_width physical(1) physical(3)] by simp_all
  show "int (length ?v) = int (length w) + 12 - 4 -
      (\<Sum>i<6. int (five_high_face_trim
        ((five_wake_grammar_step ^^ i) (five_wake_grammar_cell [a] (take p xs)))))"
    by (rule physical(2))
  show "(let u = (five_point_two_word ^^ n) w;
           v = (five_point_two_word ^^ n) ?v
       in (reflected_padded_source u 0, reflected_padded_source u 1,
           five_high_face_trim (five_high_physical_face u),
           five_high_face_step (five_high_physical_face u) 0,
           five_high_face_step (five_high_physical_face u) 1,
           five_wake_tick_channels u) =
          (reflected_padded_source v 0, reflected_padded_source v 1,
           five_high_face_trim (five_high_physical_face v),
           five_high_face_step (five_high_physical_face v) 0,
           five_high_face_step (five_high_physical_face v) 1,
           five_wake_tick_channels v))" if "n < T" for n
    using response[OF that] by simp
  have words: "map (\<lambda>n. take 2
      (five_wake_tick_channels ((five_point_two_word ^^ n) w))) [0..<min 6 T] =
    map (\<lambda>n. take 2 (five_wake_tick_channels ((five_point_two_word ^^ n) ?v)))
      [0..<min 6 T]"
    by (rule map_cong) (auto simp: response(6))
  show "blank_ledger_word id (concat (map (\<lambda>n. take 2
      (five_wake_tick_channels ((five_point_two_word ^^ n) w))) [0..<min 6 T])) =
     blank_ledger_word id (concat (map (\<lambda>n. take 2
      (five_wake_tick_channels ((five_point_two_word ^^ n) ?v))) [0..<min 6 T]))"
    by (rule arg_cong[where f="blank_ledger_word id"], rule arg_cong[where f=concat], rule words)
  show "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
    if "n \<le> T" for n
    using five_wake_six_pair_head_finite_reissue(4)
      [OF dec canonical source that initial_width physical(1) physical(3)] .
qed

text \<open>At each funded lap and phase the original and six-pair-shifted
physical states retain the entire demanded ordered head and their own
issued low faces.  The bound decreases with elapsed pairs; this is a
finite transport, not an unbounded physical return.\<close>

corollary five_wake_compiled_funded_laps:
  fixes w suffix xs :: "nat list" and a k T p lap phase :: nat
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k (6+T) @ suffix"
    and width: "2*T+16 \<le> length w"
    and actual: "take (2*T+16) (rev w) = a # xs"
    and positive: "0 < p" and repeats: "2*p \<le> length xs"
    and shift: "\<And>j. j+p < length xs \<Longrightarrow> xs ! j = xs ! (j+p)"
    and checked: "\<And>i. i < max 1
      (length (fst ((five_wake_grammar_emit ^^ 6) ([a],take p xs)))) + p \<Longrightarrow>
      five_wake_grammar_cell (fst ((five_wake_grammar_emit ^^ 6) ([a],take p xs)))
        (snd ((five_wake_grammar_emit ^^ 6) ([a],take p xs))) (int i) =
      five_wake_grammar_cell [a] (take p xs) (int i)"
    and phase: "phase < 6" and funded: "6*lap+phase < T"
  defines "n \<equiv> 6*lap+phase"
  shows "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued phase (k+lap) (T-n) @ tail"
    "\<exists>tail. (five_point_two_word ^^ (n+6)) w =
      five_wake_issued phase (Suc k+lap) (T-n) @ tail"
    "\<And>j. j < 2*(T-n)+2 \<Longrightarrow>
      five_high_physical_face ((five_point_two_word ^^ n) w) (int j) =
      five_high_physical_face ((five_point_two_word ^^ (n+6)) w) (int j)"
    "(let u = (five_point_two_word ^^ n) w; v = (five_point_two_word ^^ (n+6)) w
       in (reflected_padded_source u 0, reflected_padded_source u 1,
           five_high_face_trim (five_high_physical_face u),
           five_high_face_step (five_high_physical_face u) 0,
           five_high_face_step (five_high_physical_face u) 1) =
          (reflected_padded_source v 0, reflected_padded_source v 1,
           five_high_face_trim (five_high_physical_face v),
           five_high_face_step (five_high_physical_face v) 0,
           five_high_face_step (five_high_physical_face v) 1))"
    "five_wake_tick_channels ((five_point_two_word ^^ n) w) =
      five_wake_tick_channels ((five_point_two_word ^^ (n+6)) w)"
    "0 \<le> int (2*T+1) - 1 + blank_minimum
      (blank_ledger_repeat n five_wake_clear_effect)"
proof -
  let ?v = "(five_point_two_word ^^ 6) w"
  have time: "n < T" using funded by (simp only: n_def)
  have before: "n \<le> T" using time by arith
  have wwidth: "4+2*T \<le> length w" using width by arith
  have physical: "4+2*T \<le> length ?v"
    "int (length ?v) = int (length w) + 12 - 4 -
      (\<Sum>i<6. int (five_high_face_trim
        ((five_wake_grammar_step ^^ i) (five_wake_grammar_cell [a] (take p xs)))))"
    "take (4+2*T) (rev w) = take (4+2*T) (rev ?v)"
    by (rule five_wake_compiled_anchored_physical_return(1-3)
      [OF dec canonical source width actual positive repeats shift checked]; assumption)+
  note reissue = five_wake_six_pair_head_finite_reissue
    [OF dec canonical source before wwidth physical(1) physical(3)]
  have shift_word: "(five_point_two_word ^^ n) ?v = (five_point_two_word ^^ (n+6)) w"
    by (simp only: funpow_add comp_apply add.commute)
  have mod_phase: "n mod 6 = phase" using phase by (simp add: n_def)
  have div_lap: "n div 6 = lap" using phase by (simp add: n_def)
  show "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued phase (k+lap) (T-n) @ tail"
    using reissue(6) by (simp only: mod_phase div_lap)
  show "\<exists>tail. (five_point_two_word ^^ (n+6)) w =
      five_wake_issued phase (Suc k+lap) (T-n) @ tail"
    using reissue(3) by (simp only: mod_phase div_lap shift_word)
  show "five_high_physical_face ((five_point_two_word ^^ n) w) (int j) =
      five_high_physical_face ((five_point_two_word ^^ (n+6)) w) (int j)"
    if "j < 2*(T-n)+2" for j
    using reissue(5)[OF that] by (simp only: shift_word)
  note response = five_wake_funded_ordered_port_response
    [where n=n,
      OF dec canonical source time wwidth physical(1) physical(3)]
  show "(let u = (five_point_two_word ^^ n) w; v = (five_point_two_word ^^ (n+6)) w
       in (reflected_padded_source u 0, reflected_padded_source u 1,
           five_high_face_trim (five_high_physical_face u),
           five_high_face_step (five_high_physical_face u) 0,
           five_high_face_step (five_high_physical_face u) 1) =
          (reflected_padded_source v 0, reflected_padded_source v 1,
           five_high_face_trim (five_high_physical_face v),
           five_high_face_step (five_high_physical_face v) 0,
           five_high_face_step (five_high_physical_face v) 1))"
    using response(1-5) by (simp only: Let_def shift_word)
  show "five_wake_tick_channels ((five_point_two_word ^^ n) w) =
      five_wake_tick_channels ((five_point_two_word ^^ (n+6)) w)"
    using response(6) by (simp only: shift_word)
  show "0 \<le> int (2*T+1) - 1 + blank_minimum
      (blank_ledger_repeat n five_wake_clear_effect)" by (rule reissue(4))
qed

text \<open>Reblocking does not replenish the original issued clear run.
The ledger gives an exact finite limit even when the high grammar returns;
a further physical source must issue additional clearance to go beyond it.\<close>

lemma five_wake_issued_clearance_lap_limit:
  fixes h lap :: nat
  shows "(0 \<le> int (2*h+1) - 1 +
      blank_minimum (blank_ledger_repeat (6*lap) five_wake_clear_effect))
    \<longleftrightarrow> 6*lap \<le> h"
proof -
  have cast: "int (n) \<le> int h \<longleftrightarrow> n \<le> h" for n :: nat by simp
  have cancel: "2 * int (n) + 1 \<le> int (2*h+1) \<longleftrightarrow>
      int (n) \<le> int h" for n :: nat by simp
  show ?thesis by (simp only: five_wake_clear_guard_iff cancel cast)
qed

corollary five_wake_issued_clearance_not_unbounded:
  fixes h :: nat
  shows "\<not> (\<forall>lap. 0 \<le> int (2*h+1) - 1 +
    blank_minimum (blank_ledger_repeat (6*lap) five_wake_clear_effect))"
proof
  assume all: "\<forall>lap. 0 \<le> int (2*h+1) - 1 +
    blank_minimum (blank_ledger_repeat (6*lap) five_wake_clear_effect)"
  have "6*(h+1) \<le> h"
    using all five_wake_issued_clearance_lap_limit[of h "h+1"] by blast
  then show False by arith
qed

text \<open>The checked high return supplies a symbolic six-phase width
schedule.  Its use below still requires an actual finite wake and matching
physical prefix; the periodic grammar alone supplies no physical inlet or
additional clearance.\<close>

definition five_wake_grammar_width_delta :: "(int \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> int" where
  "five_wake_grammar_width_delta G i = 2 - int (five_wake_trim (i mod 6)) -
    int (five_high_face_trim ((five_wake_grammar_step ^^ i) G))"

lemma five_wake_grammar_width_delta_period:
  assumes returns: "(five_wake_grammar_step ^^ 6) G = G"
  shows "five_wake_grammar_width_delta G (i+6) = five_wake_grammar_width_delta G i"
proof -
  have iterate: "(five_wake_grammar_step ^^ (i+6)) G =
      (five_wake_grammar_step ^^ i) G"
    using returns by (simp only: funpow_add comp_apply)
  show ?thesis unfolding five_wake_grammar_width_delta_def
    by (simp only: iterate mod_add_self2)
qed

lemma five_wake_grammar_sum_upt:
  "sum_list (map f [0..<n]) = (\<Sum>i<n. f i)"
  by (induction n) (simp_all add: atLeast0_lessThan_Suc)

theorem five_wake_grammar_funded_width_schedule:
  fixes w suffix :: "nat list" and k T N n margin :: nat
    and G :: "int \<Rightarrow> nat"
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k T @ suffix"
    and exterior: "\<And>x. x < 0 \<Longrightarrow> G x = 0"
    and width: "N \<le> length w"
    and prefix: "take N (rev w) = map (\<lambda>i. G (int i)) [0..<N]"
    and returns: "(five_wake_grammar_step ^^ 6) G = G"
    and time: "n \<le> T" and halo: "2+2*n \<le> N"
    and margin: "0 \<le> int (length w) - int margin +
      blank_minimum (blank_ledger_word id (map (five_wake_grammar_width_delta G) [0..<n]))"
  shows "\<And>i. five_wake_grammar_width_delta G (i+6) = five_wake_grammar_width_delta G i"
    "\<And>i. i \<le> n \<Longrightarrow> int margin \<le> int (length ((five_point_two_word ^^ i) w))"
    "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued (n mod 6) (k+n div 6) (T-n) @ tail"
    "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
proof -
  have initial: "five_high_physical_face w x = G x"
    if "0 \<le> x" "x < int N" for x
    by (rule five_wake_grammar_source_prefix[OF width prefix that])
  have heads: "five_high_physical_face ((five_point_two_word ^^ i) w) x =
      (five_wake_grammar_step ^^ i) G x"
    if i: "i \<le> n" and low: "0 \<le> x" and high: "x < 2" for i :: nat and x :: int
  proof -
    have active: "i \<le> T" using i time by arith
    have available: "2+2*i \<le> N" using i halo by arith
    have bound: "five_high_physical_face w y = G y"
      if "0 \<le> y" "y < int (2+2*i)" for y
    proof -
      have "y < int N" using that(2) available by linarith
      show ?thesis by (rule initial[OF that(1) \<open>y < int N\<close>])
    qed
    have index: "x < int (2::nat)" using high by simp
    show ?thesis by (rule five_wake_grammar_tight_cone
      [where w=w and suffix=suffix and k=k and T=T and n=i and m=2 and G=G and j=x,
        OF dec canonical source exterior active _ bound low index]; (assumption | simp))
  qed
  have trims: "five_high_face_trim ((five_high_face_step ^^ i) (five_high_physical_face w)) =
      five_high_face_trim ((five_wake_grammar_step ^^ i) G)"
    if "i < n" for i
  proof -
    have active: "i \<le> T" using that time by arith
    note physical = five_wake_composite_source_faces(1)[OF dec canonical source active]
    have zero: "five_high_physical_face ((five_point_two_word ^^ i) w) 0 =
        (five_wake_grammar_step ^^ i) G 0" by (rule heads; use that in auto)
    have one: "five_high_physical_face ((five_point_two_word ^^ i) w) 1 =
        (five_wake_grammar_step ^^ i) G 1" by (rule heads; use that in auto)
    show ?thesis using zero one by (simp only: physical[symmetric] five_high_face_trim_def)
  qed
  have widths: "int (length ((five_point_two_word ^^ i) w)) = int (length w) +
      sum_list (map (five_wake_grammar_width_delta G) [0..<i])" if "i \<le> n" for i
  proof -
    have active: "i \<le> T" using that time by arith
    note physical = five_wake_physical_accumulated_width[OF dec canonical source active]
    have sumtrim: "five_high_trim_sum (five_high_physical_face w) i =
        (\<Sum>j<i. int (five_high_face_trim ((five_wake_grammar_step ^^ j) G)))"
      unfolding five_high_trim_sum_def by (rule sum.cong[OF refl]) (use trims that in auto)
    show ?thesis using physical sumtrim
      by (simp add: five_wake_grammar_sum_upt five_wake_grammar_width_delta_def
        sum_subtractf sum.distrib algebra_simps)
  qed
  show "five_wake_grammar_width_delta G (i+6) = five_wake_grammar_width_delta G i" for i
    by (rule five_wake_grammar_width_delta_period[OF returns])
  have guard: "prefix_guard id (int (length w) - int margin)
      (map (five_wake_grammar_width_delta G) [0..<n])"
    using margin by (simp add: prefix_summary_guard_iff blank_ledger_word_def)
  show "int margin \<le> int (length ((five_point_two_word ^^ i) w))"
    if "i \<le> n" for i
  proof -
    have bounded: "0 \<le> int (length w) - int margin +
        sum_list (map id (take i (map (five_wake_grammar_width_delta G) [0..<n])))"
      using guard that unfolding prefix_guard_def by auto
    have prefix: "take i (map (five_wake_grammar_width_delta G) [0..<n]) =
        map (five_wake_grammar_width_delta G) [0..<i]"
      using that by (simp add: take_map)
    show ?thesis using bounded widths[OF that] by (simp only: prefix id_def map_ident; linarith)
  qed
  note physical = five_wake_composite_source_faces[OF dec canonical source time]
  show "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued (n mod 6) (k+n div 6) (T-n) @ tail" by (rule physical(2))
  show "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
    by (rule physical(3))
qed

ML \<open>
  val checked = @{thms five_wake_grammar_cell_period five_wake_grammar_emit_lengths
    five_wake_grammar_emit_exact five_wake_grammar_emit_iterate
    five_wake_grammar_emit_checked_return five_wake_compiled_anchored_physical_return
    five_wake_compiled_funded_guard five_wake_compiled_funded_laps
    five_wake_issued_clearance_lap_limit five_wake_issued_clearance_not_unbounded
    five_wake_grammar_width_delta_period five_wake_grammar_funded_width_schedule};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted wake grammar compiler";
\<close>

end
