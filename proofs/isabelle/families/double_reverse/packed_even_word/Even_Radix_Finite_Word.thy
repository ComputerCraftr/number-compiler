theory Even_Radix_Finite_Word
  imports Even_Radix_Generic_Carry.Even_Radix_Generic_Carry
begin

text \<open>Finite least-significant-first words. These laws address value,
zero trimming and packed coordinates; they do not yet identify the full
physical reflected pair action or a Python/native implementation.\<close>

fun even_word_value :: "nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "even_word_value b [] = 0"
| "even_word_value b (digit # rest) = digit + b * even_word_value b rest"

lemma even_word_value_append:
  "even_word_value b (left @ right) = even_word_value b left +
    b^(length left) * even_word_value b right"
  by (induction left) (simp_all add: power_Suc algebra_simps)

fun even_owner_reverse_scan :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "even_owner_reverse_scan b accumulator [] = accumulator"
| "even_owner_reverse_scan b accumulator (digit # rest) =
    even_owner_reverse_scan b (accumulator*b + digit) rest"

lemma even_owner_reverse_scan_value:
  "even_owner_reverse_scan b accumulator digits =
    accumulator * b^(length digits) + even_word_value b (rev digits)"
  by (induction digits arbitrary: accumulator)
    (simp_all add: even_word_value_append power_Suc algebra_simps)

fun even_word_multiply :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "even_word_multiply b m carry [] = (if carry = 0 then [] else [carry])"
| "even_word_multiply b m carry (digit # rest) =
    ((m*digit + carry) mod b) #
      even_word_multiply b m ((m*digit + carry) div b) rest"

lemma even_word_multiply_value:
  "even_word_value b (even_word_multiply b m carry digits) =
    m * even_word_value b digits + carry"
proof (induction digits arbitrary: carry)
  case Nil
  then show ?case by simp
next
  case (Cons digit rest)
  have split: "(m*digit+carry) mod b + b * ((m*digit+carry) div b) =
      m*digit+carry"
    using div_mult_mod_eq[of "m*digit+carry" b]
    by (simp add: mult.commute add.commute)
  show ?case using Cons.IH[of "(m*digit+carry) div b"] split
    by (simp add: algebra_simps; linarith)
qed

text \<open>The two ordered carry faces below are supplied boundary ports;
composition preserves their chronology but does not issue a source.\<close>

fun even_forward_pass ::
    "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<times> nat" where
  "even_forward_pass b m [] incoming = ([], incoming)"
| "even_forward_pass b m (digit # rest) incoming =
    (let total = m*digit+incoming;
         (produced, outgoing) = even_forward_pass b m rest (total div b)
     in (total mod b # produced, outgoing))"

lemma even_forward_pass_append:
  "even_forward_pass b m (left @ right) incoming =
    (let (left_output, middle) = even_forward_pass b m left incoming;
         (right_output, outgoing) = even_forward_pass b m right middle
     in (left_output @ right_output, outgoing))"
  by (induction left arbitrary: incoming)
    (simp_all add: Let_def split: prod.splits)

lemma even_forward_pass_multiply:
  "even_word_multiply b m incoming digits =
    fst (even_forward_pass b m digits incoming) @
      (if snd (even_forward_pass b m digits incoming) = 0 then []
       else [snd (even_forward_pass b m digits incoming)])"
  by (induction digits arbitrary: incoming)
    (simp_all add: Let_def split: prod.splits)

fun even_forward_extend :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "even_forward_extend m d previous [] = [previous div d]"
| "even_forward_extend m d previous (digit # digits) =
    (m*(digit mod d) + previous div d) # even_forward_extend m d digit digits"

lemma even_forward_extend_is_pass:
  assumes m: "0 < m" and d: "0 < d" and previous: "previous < m*d"
      and digits: "list_all (\<lambda>digit. digit < m*d) source"
  shows "even_forward_extend m d previous source =
    fst (even_forward_pass (m*d) m source (previous div d)) @
      [snd (even_forward_pass (m*d) m source (previous div d))]"
  using previous digits
proof (induction source arbitrary: previous)
  case Nil
  then show ?case by simp
next
  case (Cons digit digits)
  have current: "digit < m*d" using Cons.prems(2) by simp
  have tail: "list_all (\<lambda>x. x < m*d) digits" using Cons.prems(2) by simp
  have incoming: "previous div d < m"
    by (rule even_h_port_quotient_bound[OF d Cons.prems(1)])
  have step:
    "(m*digit + previous div d) div (m*d) = digit div d"
    "(m*digit + previous div d) mod (m*d) = m*(digit mod d) + previous div d"
    by (rule generic_even_carry_quotient_and_digit[OF m d incoming])+
  show ?case using Cons.IH[OF current tail] step
    by (simp add: even_forward_pass.simps Let_def split: prod.splits)
qed

lemma even_forward_pass_bounded:
  assumes m: "0 < m" and d: "0 < d"
      and digits: "list_all (\<lambda>digit. digit < m*d) source"
      and incoming: "incoming < m"
  shows "list_all (\<lambda>digit. digit < m*d)
      (fst (even_forward_pass (m*d) m source incoming)) \<and>
    snd (even_forward_pass (m*d) m source incoming) < m"
  using digits incoming
proof (induction source arbitrary: incoming)
  case Nil
  then show ?case by simp
next
  case (Cons digit digits)
  have bound: "digit < m*d" using Cons.prems(1) by simp
  have tails: "list_all (\<lambda>x. x < m*d) digits" using Cons.prems(1) by simp
  have quotient: "(m*digit+incoming) div (m*d) = digit div d"
    by (rule generic_even_carry_quotient_and_digit(1)[OF m d Cons.prems(2)])
  have next_bound: "digit div d < m" by (rule even_h_port_quotient_bound[OF d bound])
  have remainder: "(m*digit+incoming) mod (m*d) < m*d"
    using m d by simp
  obtain produced final where pass:
    "even_forward_pass (m*d) m digits (digit div d) = (produced,final)"
    by (cases "even_forward_pass (m*d) m digits (digit div d)") auto
  show ?case using Cons.IH[OF tails next_bound] quotient remainder pass
    by (simp add: Let_def)
qed

lemma even_forward_pass_final_carry:
  assumes m: "0 < m" and d: "0 < d"
      and digits: "list_all (\<lambda>digit. digit < m*d) source"
      and incoming: "incoming < m"
  shows "snd (even_forward_pass (m*d) m source incoming) =
    (if source = [] then incoming else last source div d)"
  using digits incoming
proof (induction source arbitrary: incoming)
  case Nil
  then show ?case by simp
next
  case (Cons digit digits)
  have bound: "digit < m*d" using Cons.prems(1) by simp
  have tails: "list_all (\<lambda>x. x < m*d) digits" using Cons.prems(1) by simp
  have quotient: "(m*digit+incoming) div (m*d) = digit div d"
    by (rule generic_even_carry_quotient_and_digit(1)[OF m d Cons.prems(2)])
  have next_bound: "digit div d < m" by (rule even_h_port_quotient_bound[OF d bound])
  have tail: "snd (even_forward_pass (m*d) m digits (digit div d)) =
      (if digits = [] then digit div d else last digits div d)"
    by (rule Cons.IH[OF tails next_bound])
  obtain produced final where pass:
    "even_forward_pass (m*d) m digits (digit div d) = (produced,final)"
    by (cases "even_forward_pass (m*d) m digits (digit div d)") auto
  show ?case using quotient tail pass by (cases digits) (simp_all add: Let_def)
qed

definition even_reverse_pass ::
    "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<times> nat" where
  "even_reverse_pass b m digits incoming =
    (let (produced, outgoing) = even_forward_pass b m (rev digits) incoming
     in (rev produced, outgoing))"

lemma even_reverse_pass_append:
  "even_reverse_pass b m (left @ right) incoming =
    (let (right_output, middle) = even_reverse_pass b m right incoming;
         (left_output, outgoing) = even_reverse_pass b m left middle
     in (left_output @ right_output, outgoing))"
  by (simp add: even_reverse_pass_def even_forward_pass_append Let_def
      split: prod.splits)

lemma even_reverse_pass_final_carry:
  assumes m: "0 < m" and d: "0 < d"
      and digits: "list_all (\<lambda>digit. digit < m*d) source"
      and incoming: "incoming < m"
  shows "snd (even_reverse_pass (m*d) m source incoming) =
    (if source = [] then incoming else hd source div d)"
proof -
  have reversed: "list_all (\<lambda>digit. digit < m*d) (rev source)"
    using digits by simp
  have result:
    "snd (even_forward_pass (m*d) m (rev source) incoming) =
      (if rev source = [] then incoming else last (rev source) div d)"
    by (rule even_forward_pass_final_carry[OF m d reversed incoming])
  have "snd (even_reverse_pass (m*d) m source incoming) =
      snd (even_forward_pass (m*d) m (rev source) incoming)"
    by (simp add: even_reverse_pass_def Let_def split: prod.splits)
  then show ?thesis using result by (cases source) auto
qed

lemma even_reverse_pass_cons:
  "even_reverse_pass b m (digit # digits) incoming =
    (let (tail, carry) = even_reverse_pass b m digits incoming;
         total = m*digit+carry
     in (total mod b # tail, total div b))"
  by (simp add: even_reverse_pass_def even_forward_pass_append Let_def
      split: prod.splits)

fun even_h_digit_stencil :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "even_h_digit_stencil m d previous [] = [m*(previous mod d)]"
| "even_h_digit_stencil m d previous (digit # digits) =
    (m*(previous mod d) + digit div d) #
      even_h_digit_stencil m d digit digits"

lemma even_h_stencil_is_reverse_pass:
  assumes m: "0 < m" and d: "0 < d"
      and digits: "list_all (\<lambda>digit. digit < m*d) source"
  shows "even_h_digit_stencil m d previous source =
    (m*(previous mod d) + snd (even_reverse_pass (m*d) m source 0)) #
      fst (even_reverse_pass (m*d) m source 0)"
  using digits
proof (induction source arbitrary: previous)
  case Nil
  then show ?case by (simp add: even_reverse_pass_def)
next
  case (Cons digit digits)
  have digit: "digit < m*d" using Cons.prems by simp
  have tails: "list_all (\<lambda>x. x < m*d) digits" using Cons.prems by simp
  have zero: "0 < m" by (rule m)
  have tail_out:
    "snd (even_reverse_pass (m*d) m digits 0) =
      (if digits = [] then 0 else hd digits div d)"
    by (rule even_reverse_pass_final_carry[OF m d tails zero])
  have tail_bound: "snd (even_reverse_pass (m*d) m digits 0) < m"
  proof (cases digits)
    case Nil
    then show ?thesis using tail_out m by simp
  next
    case (Cons h t)
    have "h < m*d" using tails Cons by simp
    then have "h div d < m" by (rule even_h_port_quotient_bound[OF d])
    then show ?thesis using tail_out Cons by simp
  qed
  have source_out:
    "snd (even_reverse_pass (m*d) m (digit # digits) 0) = digit div d"
    using even_reverse_pass_final_carry[OF m d Cons.prems zero] by simp
  obtain tail carry where tail_pass:
    "even_reverse_pass (m*d) m digits 0 = (tail,carry)"
    by (cases "even_reverse_pass (m*d) m digits 0") auto
  have carry_bound: "carry < m" using tail_bound tail_pass by simp
  have produced:
    "fst (even_reverse_pass (m*d) m (digit # digits) 0) =
      (m*(digit mod d)+carry) # tail"
    using even_reverse_pass_cons[of "m*d" m digit digits 0] tail_pass
      generic_even_carry_quotient_and_digit(2)[OF m d carry_bound, of digit]
    by (simp add: Let_def)
  show ?case using Cons.IH[OF tails, of digit] source_out tail_pass produced by simp
qed

fun even_pair_digits :: "(nat \<times> nat) list \<Rightarrow> nat list" where
  "even_pair_digits [] = []"
| "even_pair_digits ((low,high) # cells) = low # high # even_pair_digits cells"

definition even_h_pair_digits ::
    "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) \<Rightarrow> (nat \<times> nat) \<Rightarrow> nat list" where
  "even_h_pair_digits m d previous current =
    (let (lp,hp) = previous; (lo,hi) = current;
         before = m*(hp mod d)+lp div d;
         first = m*(lo mod d)+hp div d;
         second = m*(hi mod d)+lo div d
     in [m*(before mod d)+first div d, m*(first mod d)+second div d])"

fun even_h_pair_trace ::
    "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list" where
  "even_h_pair_trace m d previous [] = even_h_pair_digits m d previous (0,0)"
| "even_h_pair_trace m d previous (cell # cells) =
    even_h_pair_digits m d previous cell @ even_h_pair_trace m d cell cells"

lemma even_h_pair_trace_stencil:
  "even_h_pair_trace m d (lp,hp) cells =
    even_h_digit_stencil m d (m*(hp mod d)+lp div d)
      (even_forward_extend m d hp (even_pair_digits cells))"
  by (induction cells arbitrary: lp hp)
    (auto simp: even_h_pair_digits_def Let_def algebra_simps split: prod.splits)

lemma even_h_packed_finite_two_pass:
  assumes m: "0 < m" and d: "0 < d"
      and digits: "list_all (\<lambda>digit. digit < m*d) (even_pair_digits cells)"
  defines "source \<equiv> even_pair_digits cells"
  defines "first \<equiv> even_forward_pass (m*d) m source 0"
  defines "extended \<equiv> fst first @ [snd first]"
  defines "second \<equiv> even_reverse_pass (m*d) m extended 0"
  shows "even_h_pair_trace m d (0,0) cells = snd second # fst second"
proof -
  have zero: "0 < m*d" using m d by simp
  have src: "list_all (\<lambda>digit. digit < m*d) source"
    using digits by (simp add: source_def)
  have carry: "0 < m" by (rule m)
  have forward:
    "even_forward_extend m d 0 source = fst first @ [snd first]"
    using even_forward_extend_is_pass[OF m d zero src] by (simp add: first_def)
  have bounds: "list_all (\<lambda>digit. digit < m*d) (fst first) \<and> snd first < m"
    using even_forward_pass_bounded[OF m d src carry] by (simp add: first_def)
  have md: "m \<le> m*d" using d by (cases d) (simp_all add: algebra_simps)
  have extended_bounds: "list_all (\<lambda>digit. digit < m*d) extended"
    using bounds md by (simp add: extended_def; linarith)
  have stencil:
    "even_h_digit_stencil m d 0 extended = snd second # fst second"
    using even_h_stencil_is_reverse_pass[OF m d extended_bounds, of 0]
    by (simp add: second_def)
  have packed:
    "even_h_pair_trace m d (0,0) cells = even_h_digit_stencil m d 0 extended"
    using even_h_pair_trace_stencil[of m d 0 0 cells] forward
    by (simp add: source_def extended_def)
  show ?thesis using packed stencil by simp
qed

record even_two_pass_row =
  even_forward_out :: nat
  even_reverse_out :: nat
  even_output_word :: "nat list"

definition even_two_pass_action ::
    "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> even_two_pass_row" where
  "even_two_pass_action b m digits forward_in reverse_in =
    (let (middle, forward_out) = even_forward_pass b m digits forward_in;
         (produced, reverse_out) = even_reverse_pass b m middle reverse_in
     in \<lparr>even_forward_out=forward_out, even_reverse_out=reverse_out,
          even_output_word=produced\<rparr>)"

definition even_two_pass_then ::
    "(nat \<Rightarrow> nat \<Rightarrow> even_two_pass_row) \<Rightarrow>
     (nat \<Rightarrow> nat \<Rightarrow> even_two_pass_row) \<Rightarrow>
       nat \<Rightarrow> nat \<Rightarrow> even_two_pass_row" where
  "even_two_pass_then left right = (\<lambda>forward_in reverse_in.
    let left_first = left forward_in reverse_in;
        right_row = right (even_forward_out left_first) reverse_in;
        left_row = left forward_in (even_reverse_out right_row)
    in \<lparr>even_forward_out=even_forward_out right_row,
        even_reverse_out=even_reverse_out left_row,
        even_output_word=even_output_word left_row @ even_output_word right_row\<rparr>)"

lemma even_two_pass_action_append:
  "even_two_pass_action b m (left @ right) =
    even_two_pass_then (even_two_pass_action b m left) (even_two_pass_action b m right)"
proof (rule ext)+
  fix forward_in reverse_in
  obtain left_middle left_forward where left_forward:
    "even_forward_pass b m left forward_in = (left_middle,left_forward)"
    by (cases "even_forward_pass b m left forward_in") auto
  obtain right_middle right_forward where right_forward:
    "even_forward_pass b m right left_forward = (right_middle,right_forward)"
    by (cases "even_forward_pass b m right left_forward") auto
  obtain right_output middle_reverse where right_reverse:
    "even_reverse_pass b m right_middle reverse_in = (right_output,middle_reverse)"
    by (cases "even_reverse_pass b m right_middle reverse_in") auto
  obtain left_output final_reverse where left_reverse:
    "even_reverse_pass b m left_middle middle_reverse = (left_output,final_reverse)"
    by (cases "even_reverse_pass b m left_middle middle_reverse") auto
  have forward:
    "even_forward_pass b m (left @ right) forward_in =
      (left_middle @ right_middle,right_forward)"
    using even_forward_pass_append[of b m left right forward_in]
      left_forward right_forward by (simp add: Let_def)
  have reverse:
    "even_reverse_pass b m (left_middle @ right_middle) reverse_in =
      (left_output @ right_output,final_reverse)"
    using even_reverse_pass_append[of b m left_middle right_middle reverse_in]
      right_reverse left_reverse by (simp add: Let_def)
  obtain provisional provisional_carry where provisional:
    "even_reverse_pass b m left_middle reverse_in = (provisional,provisional_carry)"
    by (cases "even_reverse_pass b m left_middle reverse_in") auto
  show "even_two_pass_action b m (left @ right) forward_in reverse_in =
      even_two_pass_then (even_two_pass_action b m left)
        (even_two_pass_action b m right) forward_in reverse_in"
    using provisional forward reverse left_forward right_forward left_reverse right_reverse
    by (simp add: even_two_pass_action_def even_two_pass_then_def Let_def)
qed

fun even_low_trim :: "nat list \<Rightarrow> nat \<times> nat list" where
  "even_low_trim [] = (0,[])"
| "even_low_trim (digit # rest) =
    (if digit = 0 then
      (let tail = even_low_trim rest in (Suc (fst tail), snd tail))
     else (0, digit # rest))"

lemma even_low_trim_value:
  "even_word_value b digits = b^(fst (even_low_trim digits)) *
    even_word_value b (snd (even_low_trim digits))"
  by (induction digits) (auto simp: Let_def power_Suc algebra_simps)

lemma even_low_trim_width:
  "length digits = fst (even_low_trim digits) + length (snd (even_low_trim digits))"
  by (induction digits) (auto simp: Let_def)

lemma even_low_trim_zero_or_nonzero_head:
  "snd (even_low_trim digits) = [] \<or> hd (snd (even_low_trim digits)) \<noteq> 0"
  by (induction digits) (auto simp: Let_def)

lemma even_low_trim_decomposition:
  "digits = replicate (fst (even_low_trim digits)) 0 @ snd (even_low_trim digits)"
  by (induction digits) (auto simp: Let_def)

lemma even_word_append_high_zeros:
  "even_word_value b (digits @ replicate n 0) = even_word_value b digits"
proof -
  have "even_word_value b (replicate n 0) = 0" by (induction n) simp_all
  then show ?thesis by (simp add: even_word_value_append)
qed

lemma even_reverse_pass_low_normalization:
  "snd (even_low_trim
      (snd (even_reverse_pass b m digits 0) #
        fst (even_reverse_pass b m digits 0))) =
    snd (even_low_trim (rev (even_word_multiply b m 0 (rev digits))))"
proof -
  obtain produced carry where pass:
    "even_forward_pass b m (rev digits) 0 = (produced,carry)"
    by (cases "even_forward_pass b m (rev digits) 0") auto
  have mul:
    "even_word_multiply b m 0 (rev digits) =
      produced @ (if carry = 0 then [] else [carry])"
    using even_forward_pass_multiply[where b=b and m=m and incoming=0
      and digits="rev digits"] pass by simp
  show ?thesis using pass mul
    by (cases "carry = 0") (simp_all add: even_reverse_pass_def Let_def)
qed

definition even_high_trim :: "nat list \<Rightarrow> nat list" where
  "even_high_trim digits = rev (snd (even_low_trim (rev digits)))"

lemma even_h_packed_normalized_two_pass:
  assumes m: "0 < m" and d: "0 < d"
      and digits: "list_all (\<lambda>digit. digit < m*d) (even_pair_digits cells)"
  defines "source \<equiv> even_pair_digits cells"
  defines "first \<equiv> even_forward_pass (m*d) m source 0"
  defines "extended \<equiv> fst first @ [snd first]"
  shows "even_high_trim (snd (even_low_trim (even_h_pair_trace m d (0,0) cells))) =
    even_high_trim (snd (even_low_trim
      (rev (even_word_multiply (m*d) m 0 (rev extended)))))"
proof -
  have packed:
    "even_h_pair_trace m d (0,0) cells =
      snd (even_reverse_pass (m*d) m extended 0) #
        fst (even_reverse_pass (m*d) m extended 0)"
    using even_h_packed_finite_two_pass[OF m d digits]
    by (simp add: source_def first_def extended_def)
  have trim:
    "snd (even_low_trim (even_h_pair_trace m d (0,0) cells)) =
      snd (even_low_trim (rev (even_word_multiply (m*d) m 0 (rev extended))))"
    using even_reverse_pass_low_normalization[of "m*d" m extended] packed by simp
  show ?thesis using trim by simp
qed

lemma even_high_trim_decomposition:
  "digits = even_high_trim digits @ replicate (fst (even_low_trim (rev digits))) 0"
proof -
  have split: "rev digits = replicate (fst (even_low_trim (rev digits))) 0 @
      snd (even_low_trim (rev digits))"
    by (rule even_low_trim_decomposition)
  have reversed: "rev (rev digits) = rev (snd (even_low_trim (rev digits))) @
      rev (replicate (fst (even_low_trim (rev digits))) 0)"
    using arg_cong[OF split, where f=rev] by simp
  show ?thesis using reversed by (simp add: even_high_trim_def)
qed

lemma even_high_trim_value:
  "even_word_value b (even_high_trim digits) = even_word_value b digits"
  using even_high_trim_decomposition[of digits]
  by (metis even_word_append_high_zeros)

lemma even_high_trim_width:
  "length digits = fst (even_low_trim (rev digits)) + length (even_high_trim digits)"
  using even_low_trim_width[of "rev digits"]
  by (simp add: even_high_trim_def)

lemma even_low_trim_zero_prefix:
  "even_low_trim (replicate n 0 @ digits) =
    (n + fst (even_low_trim digits), snd (even_low_trim digits))"
  by (induction n) (simp_all add: Let_def)

lemma even_low_trim_replicate_zeros [simp]:
  "even_low_trim (replicate n 0) = (n,[])"
  by (induction n) (simp_all add: Let_def)

lemma even_high_trim_append_zeros:
  "even_high_trim (digits @ replicate n 0) = even_high_trim digits"
  by (simp add: even_high_trim_def even_low_trim_zero_prefix)

lemma even_high_trim_idempotent:
  "even_high_trim (even_high_trim digits) = even_high_trim digits"
  using even_high_trim_decomposition[of digits]
    even_high_trim_append_zeros[of "even_high_trim digits"
      "fst (even_low_trim (rev digits))"] by metis

lemma even_normalized_append_high_zeros:
  "even_high_trim (snd (even_low_trim (digits @ replicate n 0))) =
    even_high_trim (snd (even_low_trim digits))"
proof (induction digits)
  case Nil
  then show ?case by (simp add: even_low_trim_zero_prefix even_high_trim_def)
next
  case (Cons digit digits)
  then show ?case using even_high_trim_append_zeros[of "digit # digits" n]
    by (cases "digit = 0") (simp_all add: Let_def)
qed

lemma even_multiply_zero_prefix:
  assumes "0 < b"
  shows "even_word_multiply b m 0 (replicate n 0 @ digits) =
    replicate n 0 @ even_word_multiply b m 0 digits"
  using assms by (induction n) simp_all

lemma even_normalized_reverse_multiply_high_padding:
  assumes "0 < b"
  shows "even_high_trim (snd (even_low_trim
      (rev (even_word_multiply b m 0 (rev digits))))) =
    even_high_trim (snd (even_low_trim
      (rev (even_word_multiply b m 0 (rev (even_high_trim digits))))))"
proof -
  let ?n = "fst (even_low_trim (rev digits))"
  have split: "digits = even_high_trim digits @ replicate ?n 0"
    by (rule even_high_trim_decomposition)
  have reversed: "rev digits = replicate ?n 0 @ rev (even_high_trim digits)"
    using arg_cong[OF split, of rev] by simp
  have multiplied:
    "even_word_multiply b m 0 (rev digits) =
      replicate ?n 0 @ even_word_multiply b m 0 (rev (even_high_trim digits))"
    by (subst reversed) (rule even_multiply_zero_prefix[OF assms])
  show ?thesis by (subst multiplied) (simp add: even_normalized_append_high_zeros)
qed

lemma even_normalized_reverse_high_trim:
  "even_high_trim (snd (even_low_trim (rev digits))) =
    even_high_trim (snd (even_low_trim (rev (even_high_trim digits))))"
proof -
  let ?n = "fst (even_low_trim (rev digits))"
  have split: "digits = even_high_trim digits @ replicate ?n 0"
    by (rule even_high_trim_decomposition)
  show ?thesis by (subst split) (simp add: even_low_trim_zero_prefix)
qed

lemma even_high_trim_last_nonzero:
  "even_high_trim digits = [] \<or> last (even_high_trim digits) \<noteq> 0"
  using even_low_trim_zero_or_nonzero_head[of "rev digits"]
  by (cases "snd (even_low_trim (rev digits))") (simp_all add: even_high_trim_def)

lemma even_low_trim_nonzero_head:
  assumes "digits = [] \<or> hd digits \<noteq> 0"
  shows "snd (even_low_trim digits) = digits"
  using assms by (cases digits) simp_all

lemma even_normalized_reverse_high_trim_value:
  "even_word_value b
      (even_high_trim (snd (even_low_trim (rev (even_high_trim digits))))) =
    even_word_value b (rev (even_high_trim digits))"
proof -
  have head: "rev (even_high_trim digits) = [] \<or>
      hd (rev (even_high_trim digits)) \<noteq> 0"
    using even_high_trim_last_nonzero[of digits] by (metis hd_rev rev_is_Nil_conv)
  have low: "snd (even_low_trim (rev (even_high_trim digits))) =
      rev (even_high_trim digits)"
    by (rule even_low_trim_nonzero_head[OF head])
  show ?thesis using low even_high_trim_value by simp
qed

definition even_word_reflected_step :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "even_word_reflected_step b m digits =
    even_high_trim (even_word_multiply b m 0 (rev (even_high_trim digits)))"

lemma even_word_reflected_step_value:
  "even_word_value b (even_word_reflected_step b m digits) =
    m * even_word_value b (rev (even_high_trim digits))"
  by (simp add: even_word_reflected_step_def even_high_trim_value
      even_word_multiply_value)

lemma even_word_reflected_step_owner_equation:
  assumes canonical: "even_high_trim digits = digits"
  shows "even_word_value b (even_word_reflected_step b m digits) =
    m * even_owner_reverse_scan b 0 digits"
  using canonical even_word_reflected_step_value[of b m digits]
    even_owner_reverse_scan_value[of b 0 digits] by simp

lemma even_word_reflected_step_width:
  "length (even_word_multiply b m 0 (rev (even_high_trim digits))) =
    fst (even_low_trim (rev (even_word_multiply b m 0 (rev (even_high_trim digits))))) +
      length (even_word_reflected_step b m digits)"
  using even_high_trim_width[of "even_word_multiply b m 0 (rev (even_high_trim digits))"]
  by (simp add: even_word_reflected_step_def)

lemma even_forward_extended_value:
  "even_word_value b
      (fst (even_forward_pass b m source 0) @ [snd (even_forward_pass b m source 0)]) =
    m * even_word_value b source"
proof -
  obtain produced carry where pass: "even_forward_pass b m source 0 = (produced,carry)"
    by (cases "even_forward_pass b m source 0") auto
  have mul: "even_word_multiply b m 0 source =
      produced @ (if carry = 0 then [] else [carry])"
    using even_forward_pass_multiply[where b=b and m=m and incoming=0 and digits=source]
      pass by simp
  have value_eq: "even_word_value b (even_word_multiply b m 0 source) =
      m * even_word_value b source"
    by (simp add: even_word_multiply_value)
  show ?thesis using mul value_eq pass even_word_append_high_zeros[of b produced 1]
    by (cases "carry = 0") simp_all
qed

text \<open>Finite source-word identity only. The exact implementation must
still issue these digits and respect its allocation and physical budgets.\<close>

lemma even_h_packed_physical_pair_word:
  assumes m: "0 < m" and d: "0 < d"
      and digits: "list_all (\<lambda>digit. digit < m*d) (even_pair_digits cells)"
  defines "source \<equiv> even_pair_digits cells"
  defines "first \<equiv> even_forward_pass (m*d) m source 0"
  defines "extended \<equiv> fst first @ [snd first]"
  shows "even_word_value (m*d)
       (even_word_reflected_step (m*d) m (even_word_reflected_step (m*d) m extended)) =
     m * even_word_value (m*d)
       (even_high_trim (snd (even_low_trim (even_h_pair_trace m d (0,0) cells))))"
    and "even_word_value (m*d) extended = m * even_word_value (m*d) source"
proof -
  let ?b = "m*d"
  let ?raw = "even_word_multiply ?b m 0 (rev (even_high_trim extended))"
  have positive: "0 < ?b" using m d by simp
  have packed:
    "even_high_trim (snd (even_low_trim (even_h_pair_trace m d (0,0) cells))) =
      even_high_trim (snd (even_low_trim
        (rev (even_word_multiply ?b m 0 (rev extended)))))"
    using even_h_packed_normalized_two_pass[OF m d digits]
    by (simp add: source_def first_def extended_def)
  have padded:
    "even_high_trim (snd (even_low_trim
       (rev (even_word_multiply ?b m 0 (rev extended))))) =
     even_high_trim (snd (even_low_trim (rev ?raw)))"
    by (rule even_normalized_reverse_multiply_high_padding[OF positive])
  have trimmed:
    "even_high_trim (snd (even_low_trim (rev ?raw))) =
      even_high_trim (snd (even_low_trim (rev (even_high_trim ?raw))))"
    by (rule even_normalized_reverse_high_trim)
  have value_eq:
    "even_word_value ?b (even_high_trim (snd (even_low_trim (rev (even_high_trim ?raw))))) =
      even_word_value ?b (rev (even_high_trim ?raw))"
    by (rule even_normalized_reverse_high_trim_value)
  have second:
    "even_word_value ?b
       (even_word_reflected_step ?b m (even_word_reflected_step ?b m extended)) =
      m * even_word_value ?b (rev (even_word_reflected_step ?b m extended))"
    using even_word_reflected_step_value[of ?b m "even_word_reflected_step ?b m extended"]
    by (simp add: even_word_reflected_step_def even_high_trim_idempotent)
  show "even_word_value ?b
       (even_word_reflected_step ?b m (even_word_reflected_step ?b m extended)) =
     m * even_word_value ?b
       (even_high_trim (snd (even_low_trim (even_h_pair_trace m d (0,0) cells))))"
    using packed padded trimmed value_eq second by (simp add: even_word_reflected_step_def)
  show "even_word_value ?b extended = m * even_word_value ?b source"
    using even_forward_extended_value[of ?b m source] by (simp add: extended_def first_def)
qed

text \<open>Binding the packed source to an original finite source word.
This remains a word-level equation, not a Python iterator refinement.\<close>

lemma even_h_source_first_step:
  fixes b m :: nat
  assumes inlet: "even_pair_digits cells = rev (even_high_trim digits)"
  defines "source \<equiv> even_pair_digits cells"
  defines "first \<equiv> even_forward_pass b m source 0"
  defines "extended \<equiv> fst first @ [snd first]"
  shows "even_high_trim extended = even_word_reflected_step b m digits"
proof -
  have multiply:
    "even_word_multiply b m 0 source =
       fst first @ (if snd first = 0 then [] else [snd first])"
    using even_forward_pass_multiply[where b=b and m=m and incoming=0 and digits=source]
    by (simp add: first_def)
  have high_zero: "even_high_trim (fst first @ [0]) = even_high_trim (fst first)"
    using even_high_trim_append_zeros[of "fst first" 1] by simp
  show ?thesis
    using inlet multiply high_zero
    by (cases "snd first = 0")
      (simp_all add: source_def extended_def even_word_reflected_step_def)
qed

lemma even_h_source_triple_value:
  assumes m: "0 < m" and d: "0 < d"
      and bounds: "list_all (\<lambda>digit. digit < m*d) (even_pair_digits cells)"
      and inlet: "even_pair_digits cells = rev (even_high_trim digits)"
  defines "source \<equiv> even_pair_digits cells"
  defines "first \<equiv> even_forward_pass (m*d) m source 0"
  defines "extended \<equiv> fst first @ [snd first]"
  shows "even_word_value (m*d)
       (even_word_reflected_step (m*d) m
         (even_word_reflected_step (m*d) m
           (even_word_reflected_step (m*d) m digits))) =
    m * even_word_value (m*d)
      (even_high_trim (snd (even_low_trim (even_h_pair_trace m d (0,0) cells))))"
proof -
  have first_step:
    "even_high_trim extended = even_word_reflected_step (m*d) m digits"
    using even_h_source_first_step[OF inlet, where b="m*d" and m=m]
    by (simp add: source_def first_def extended_def)
  have trim_step:
    "even_word_reflected_step (m*d) m extended =
      even_word_reflected_step (m*d) m (even_word_reflected_step (m*d) m digits)"
    using first_step
    by (simp add: even_word_reflected_step_def even_high_trim_idempotent)
  have pair:
    "even_word_value (m*d)
       (even_word_reflected_step (m*d) m
         (even_word_reflected_step (m*d) m extended)) =
     m * even_word_value (m*d)
       (even_high_trim (snd (even_low_trim (even_h_pair_trace m d (0,0) cells))))"
    using even_h_packed_physical_pair_word[OF m d bounds]
    by (simp add: source_def first_def extended_def)
  show ?thesis using pair trim_step by simp
qed

text \<open>Zero padding represents a packed high half-cell, not an
additional physical digit. All statements remain conditional on source digits.\<close>

lemma even_forward_zeros_zero:
  "even_forward_pass b m (replicate n 0) 0 = (replicate n 0,0)"
  by (induction n) (simp_all add: Let_def)

lemma even_forward_zero_padding:
  assumes carry: "carry < b"
  shows "even_forward_pass b m (replicate n 0) carry =
    (if n = 0 then ([],carry)
     else (carry # replicate (n-1) 0,0))"
  using carry
  by (cases n) (simp_all add: Let_def mod_less div_less even_forward_zeros_zero)

lemma even_forward_extended_high_padding:
  assumes m: "0 < m" and d: "0 < d"
      and digits: "list_all (\<lambda>digit. digit < m*d) source"
  shows "even_high_trim
      (fst (even_forward_pass (m*d) m (source @ replicate n 0) 0) @
        [snd (even_forward_pass (m*d) m (source @ replicate n 0) 0)]) =
    even_high_trim
      (fst (even_forward_pass (m*d) m source 0) @
        [snd (even_forward_pass (m*d) m source 0)])"
proof -
  obtain produced carry where pass:
    "even_forward_pass (m*d) m source 0 = (produced,carry)"
    by (cases "even_forward_pass (m*d) m source 0") auto
  have c_lt: "carry < m"
    using even_forward_pass_bounded[OF m d digits m] pass by simp
  have md: "m \<le> m*d" using d by (cases d) (simp_all add: algebra_simps)
  have bound: "carry < m*d" by (rule less_le_trans[OF c_lt md])
  have pad: "even_forward_pass (m*d) m (replicate n 0) carry =
    (if n = 0 then ([],carry) else (carry # replicate (n-1) 0,0))"
    by (rule even_forward_zero_padding[OF bound])
  have zero: "even_high_trim ((produced @ [carry]) @ replicate n 0) =
      even_high_trim (produced @ [carry])"
    by (rule even_high_trim_append_zeros)
  have pad_word: "(if n = 0 then [] else carry # replicate (n-1) 0) @
      [if n = 0 then carry else 0] = carry # replicate n 0"
    by (cases n) (simp_all add: replicate_app_Cons_same)
  show ?thesis
    using zero pad_word
    by (simp add: even_forward_pass_append pass pad Let_def append_assoc split: if_splits)

qed

lemma even_h_source_first_step_padded:
  assumes m: "0 < m" and d: "0 < d"
      and bounds: "list_all (\<lambda>digit. digit < m*d) (even_pair_digits cells)"
      and inlet: "even_pair_digits cells =
        even_high_trim (rev (even_high_trim digits)) @ replicate n 0"
  defines "source \<equiv> even_pair_digits cells"
  defines "first \<equiv> even_forward_pass (m*d) m source 0"
  defines "extended \<equiv> fst first @ [snd first]"
  shows "even_high_trim extended = even_word_reflected_step (m*d) m digits"
proof -
  let ?raw = "rev (even_high_trim digits)"
  let ?trimmed = "even_high_trim ?raw"
  let ?padding = "fst (even_low_trim (rev ?raw))"
  let ?base = "even_forward_pass (m*d) m ?raw 0"
  let ?trimmed_pass = "even_forward_pass (m*d) m ?trimmed 0"
  have trimmed_bounds: "list_all (\<lambda>digit. digit < m*d) ?trimmed"
    using bounds inlet by simp
  have decomposition: "?raw = ?trimmed @ replicate ?padding 0"
    by (rule even_high_trim_decomposition)
  have padded_source:
    "even_high_trim extended =
      even_high_trim (fst ?trimmed_pass @ [snd ?trimmed_pass])"
    using even_forward_extended_high_padding[OF m d trimmed_bounds, of n] inlet
    by (simp add: source_def first_def extended_def)
  have padded_raw:
    "even_high_trim (fst ?base @ [snd ?base]) =
      even_high_trim (fst ?trimmed_pass @ [snd ?trimmed_pass])"
    using even_forward_extended_high_padding[OF m d trimmed_bounds, of ?padding]
      decomposition by simp
  have multiply: "even_word_multiply (m*d) m 0 ?raw =
      fst ?base @ (if snd ?base = 0 then [] else [snd ?base])"
    by (rule even_forward_pass_multiply)
  have zero: "even_high_trim (fst ?base @ [0]) = even_high_trim (fst ?base)"
    using even_high_trim_append_zeros[of "fst ?base" 1] by simp
  show ?thesis using padded_source padded_raw multiply zero
    by (cases "snd ?base = 0") (simp_all add: even_word_reflected_step_def)
qed

lemma even_h_source_triple_value_padded:
  assumes m: "0 < m" and d: "0 < d"
      and bounds: "list_all (\<lambda>digit. digit < m*d) (even_pair_digits cells)"
      and inlet: "even_pair_digits cells =
        even_high_trim (rev (even_high_trim digits)) @ replicate n 0"
  defines "source \<equiv> even_pair_digits cells"
  defines "first \<equiv> even_forward_pass (m*d) m source 0"
  defines "extended \<equiv> fst first @ [snd first]"
  shows "even_word_value (m*d)
       (even_word_reflected_step (m*d) m
         (even_word_reflected_step (m*d) m
           (even_word_reflected_step (m*d) m digits))) =
    m * even_word_value (m*d)
      (even_high_trim (snd (even_low_trim (even_h_pair_trace m d (0,0) cells))))"
proof -
  have first_step:
    "even_high_trim extended = even_word_reflected_step (m*d) m digits"
    using even_h_source_first_step_padded[OF m d bounds inlet]
    by (simp add: source_def first_def extended_def)
  have trim_step:
    "even_word_reflected_step (m*d) m extended =
      even_word_reflected_step (m*d) m (even_word_reflected_step (m*d) m digits)"
    using first_step
    by (simp add: even_word_reflected_step_def even_high_trim_idempotent)
  have pair:
    "even_word_value (m*d)
       (even_word_reflected_step (m*d) m
         (even_word_reflected_step (m*d) m extended)) =
     m * even_word_value (m*d)
       (even_high_trim (snd (even_low_trim (even_h_pair_trace m d (0,0) cells))))"
    using even_h_packed_physical_pair_word[OF m d bounds]
    by (simp add: source_def first_def extended_def)
  show ?thesis using pair trim_step by simp
qed

lemma even_h_normalized_width_accounting:
  fixes m d :: nat and cells :: "(nat \<times> nat) list"
  defines "raw \<equiv> even_h_pair_trace m d (0,0) cells"
  defines "low \<equiv> snd (even_low_trim raw)"
  defines "normalized \<equiv> even_high_trim low"
  shows "length raw = fst (even_low_trim raw) +
      fst (even_low_trim (rev low)) + length normalized"
  using even_low_trim_width[of raw] even_high_trim_width[of low]
  by (simp add: low_def normalized_def)

text \<open>The scaled physical word has its own carry and width. A zero
word is represented by the owner as one digit, not as an empty trimmed word.\<close>

definition even_owner_word_width :: "nat list \<Rightarrow> nat" where
  "even_owner_word_width digits =
    (if even_high_trim digits = [] then 1 else length (even_high_trim digits))"

lemma even_scaled_word_value_and_width:
  fixes b m :: nat and digits :: "nat list"
  defines "pass \<equiv> even_forward_pass b m digits 0"
  defines "extended \<equiv> fst pass @ [snd pass]"
  shows "even_word_value b extended = m * even_word_value b digits"
    and "length extended = fst (even_low_trim (rev extended)) +
      length (even_high_trim extended)"
    and "even_owner_word_width extended =
      (if even_high_trim extended = [] then 1 else length (even_high_trim extended))"
  using even_forward_extended_value[of b m digits] even_high_trim_width[of extended]
  by (simp_all add: pass_def extended_def even_owner_word_width_def)

text \<open>The following induction transports a supplied pair bridge only;
it does not prove that any physical source admits the predicate or bridge.\<close>

fun even_iter :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "even_iter action 0 x = x"
| "even_iter action (Suc n) x = action (even_iter action n x)"

lemma even_iter_invariant:
  assumes initial: "P x" and closed: "\<And>y. P y \<Longrightarrow> P (action y)"
  shows "P (even_iter action n x)"
  using initial by (induction n) (auto intro: closed)

lemma even_pair_bridge_odd_alignment:
  assumes first: "T seed = m*C0" and initial: "P C0"
      and closed: "\<And>c. P c \<Longrightarrow> P (H c)"
      and pair: "\<And>c. P c \<Longrightarrow> T (T (m*c)) = m * H c"
  shows "even_iter T (2*k+1) seed = m * even_iter H k C0"
proof (induction k)
  case 0
  then show ?case using first by simp
next
  case (Suc k)
  have invariant: "P (even_iter H k C0)"
    by (rule even_iter_invariant[OF initial closed])
  have bridge: "T (T (m * even_iter H k C0)) = m * H (even_iter H k C0)"
    by (rule pair[OF invariant])
  have index: "2 * Suc k + 1 = Suc (Suc (2*k+1))" by simp
  show ?case using Suc.IH bridge by (simp only: index even_iter.simps)
qed

lemma even_pair_bridge_even_alignment:
  assumes first: "T seed = m*C0" and initial: "P C0"
      and closed: "\<And>c. P c \<Longrightarrow> P (H c)"
      and pair: "\<And>c. P c \<Longrightarrow> T (T (m*c)) = m * H c"
  shows "even_iter T (2*k+2) seed = T (m * even_iter H k C0)"
  using even_pair_bridge_odd_alignment[OF first initial closed pair, of k]
  by (simp add: even_iter.simps)

fun even_unpack_cells :: "nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "even_unpack_cells b [] = []"
| "even_unpack_cells b (cell # rest) =
    (cell mod b) # (cell div b) # even_unpack_cells b rest"

lemma even_unpack_pair_digits:
  "even_pair_digits (map (\<lambda>cell. (cell mod b,cell div b)) cells) =
    even_unpack_cells b cells"
  by (induction cells) simp_all

lemma even_unpack_single_cell:
  assumes "0 < b" "low < b"
  shows "even_unpack_cells b [low + b*high] = [low,high]"
  using assms by (simp add: div_mult_self2)

lemma even_unpack_cells_value:
  "even_word_value b (even_unpack_cells b cells) = even_word_value (b*b) cells"
proof (induction cells)
  case Nil
  then show ?case by simp
next
  case (Cons cell cells)
  have split: "cell mod b + b*(cell div b) = cell"
    using div_mult_mod_eq[of cell b] by (simp add: mult.commute add.commute)
  show ?case using Cons.IH split by (simp add: algebra_simps; linarith)
qed

lemma even_unpack_cells_width:
  "length (even_unpack_cells b cells) = 2 * length cells"
  by (induction cells) simp_all

ML \<open>
 val checked = @{thms even_word_value_append even_owner_reverse_scan_value
   even_word_multiply_value even_forward_pass_append
   even_forward_pass_multiply even_forward_extend_is_pass even_forward_pass_bounded
   even_forward_pass_final_carry
   even_reverse_pass_append even_reverse_pass_final_carry
   even_reverse_pass_cons even_h_stencil_is_reverse_pass
   even_h_pair_trace_stencil even_h_packed_finite_two_pass
   even_two_pass_action_append even_low_trim_value
   even_low_trim_width even_low_trim_zero_or_nonzero_head
   even_low_trim_decomposition even_word_append_high_zeros
   even_reverse_pass_low_normalization
   even_h_packed_normalized_two_pass even_high_trim_decomposition
   even_high_trim_value even_high_trim_width even_low_trim_zero_prefix
   even_low_trim_replicate_zeros
   even_high_trim_append_zeros even_high_trim_idempotent
   even_normalized_append_high_zeros even_multiply_zero_prefix
   even_normalized_reverse_multiply_high_padding even_normalized_reverse_high_trim
   even_high_trim_last_nonzero
   even_low_trim_nonzero_head even_normalized_reverse_high_trim_value
   even_word_reflected_step_value even_word_reflected_step_owner_equation
   even_word_reflected_step_width even_forward_extended_value
   even_h_packed_physical_pair_word even_h_source_first_step
   even_h_source_triple_value even_forward_zeros_zero even_forward_zero_padding
   even_forward_extended_high_padding even_h_source_first_step_padded
   even_h_source_triple_value_padded even_h_normalized_width_accounting
   even_scaled_word_value_and_width even_iter_invariant
   even_pair_bridge_odd_alignment even_pair_bridge_even_alignment
   even_unpack_pair_digits even_unpack_single_cell
   even_unpack_cells_value even_unpack_cells_width};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>
end
