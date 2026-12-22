theory Double_Reverse_Seed196_Reduction
  imports Double_Reverse_Seed196_Run.Double_Reverse_Seed196_Run
begin
text \<open>Reduce the local cell without recursive division on decimal inputs.
The branch for larger natural numbers preserves the unrestricted equation.\<close>
lemma rail_decimal_cell:
  "aperture_carry d inlet =
    (if d < 10 then (if 5 \<le> d then 2*(d-5) else 2*d) + threshold5_digit inlet
     else double_reverse_first_pass_cell inlet d)"
proof (cases "d < 10")
  case True
  have bit: "threshold5_digit inlet \<le> 1" by (simp add: threshold5_digit_def)
  note balance = decimal_double_digit_carry[OF True bit]
  show ?thesis unfolding aperture_carry_def double_reverse_first_pass_cell_def
    using balance True by (cases "5 \<le> d"; simp; arith)
next
  case False then show ?thesis by (simp add: aperture_carry_def)
qed

declare aperture_carry_def [code drop]
declare rail_decimal_cell [code]
text \<open>The executable form keeps the adjacent input digit as a carry
port. It traverses the window once; it does not repeatedly index from the
head of the list. Both equations are valid for arbitrary natural-number inputs,
so this transformation adds no decimal or boundary assumptions.\<close>

fun aperture_row_left :: "nat list \<Rightarrow> nat \<Rightarrow> nat list" where
  "aperture_row_left [] inlet = []"
| "aperture_row_left (d # ds) inlet =
    aperture_carry d inlet # aperture_row_left ds d"

fun aperture_row_right :: "nat list \<Rightarrow> nat \<Rightarrow> nat list" where
  "aperture_row_right [] inlet = []"
| "aperture_row_right [d] inlet = [aperture_carry d inlet]"
| "aperture_row_right (d # e # ds) inlet =
    aperture_carry d e # aperture_row_right (e # ds) inlet"

lemma aperture_row_left_length [simp]:
  "length (aperture_row_left ds inlet) = length ds"
  by (induction ds arbitrary: inlet) simp_all

lemma aperture_row_right_length [simp]:
  "length (aperture_row_right ds inlet) = length ds"
  by (induction ds inlet rule: aperture_row_right.induct) simp_all

lemma aperture_row_left_nth:
  assumes "i < length ds"
  shows "aperture_row_left ds inlet ! i = aperture_carry (ds ! i)
    (if i = 0 then inlet else ds ! (i-1))"
  using assms
  proof (induction ds arbitrary: i inlet)
  case Nil then show ?case by simp
next
  case (Cons d ds) then show ?case by (cases i) auto
qed

lemma aperture_row_right_nth:
  assumes "i < length ds"
  shows "aperture_row_right ds inlet ! i = aperture_carry (ds ! i)
    (if Suc i < length ds then ds ! Suc i else inlet)"
  using assms

proof (induction ds inlet arbitrary: i rule: aperture_row_right.induct)
  case (1 inlet) then show ?case by simp
next
  case (2 d inlet) then show ?case by (cases i) auto
next
  case (3 d e ds inlet) then show ?case by (cases i) auto
qed

lemma aperture_row_linear:
  "aperture_row ds inlet right =
    (if right then aperture_row_right ds inlet else aperture_row_left ds inlet)"
  by (rule nth_equalityI)
    (auto simp: aperture_row_def aperture_row_left_nth aperture_row_right_nth)

declare aperture_row_def [code drop]
declare aperture_row_linear [code]

ML \<open>
  val checked = @{thms aperture_row_linear};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted linear physical aperture";
\<close>


lemma rail4_first_interval:
  "case rail4_run 12 0 rail4_initial of None \<Rightarrow> False
   | Some V \<Rightarrow> length V = 14 \<and> rail4_agrees V"
  by code_simp

ML \<open>
 val checked = @{thms rail_decimal_cell rail4_first_interval};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted interval reduction";
\<close>
end
