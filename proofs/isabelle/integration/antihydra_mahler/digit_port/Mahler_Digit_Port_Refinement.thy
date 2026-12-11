theory Mahler_Digit_Port_Refinement
  imports Complex_Main
begin

text \<open>The digit observer compares the exact fractional inlet against
the one-step parity interval. A whole 1/150 cell can refuse at the second
step when it lies on either side of the pulled-back next parity interval.\<close>

lemma mahler_first_port_interval:
  fixes t parity :: real
  shows "(0 \<le> (3*t-parity)/2 \<and> (3*t-parity)/2 < 1/2) \<longleftrightarrow>
    parity \<le> 3*t \<and> 3*t < parity+1"
  by (auto simp: le_divide_eq divide_less_eq)

theorem mahler_second_port_cell_refusal:
  fixes t cell parity next_parity :: real
  assumes cell: "cell \<le> 150*t" "150*t < cell+1"
      and refused: "9*(cell+1) \<le> 150*(3*parity+2*next_parity) \<or>
        150*(3*parity+2*next_parity+2) \<le> 9*cell"
  shows "\<not> (0 \<le> (3*((3*t-parity)/2)-next_parity)/2 \<and>
    (3*((3*t-parity)/2)-next_parity)/2 < 1/2)"
proof
  assume safe: "0 \<le> (3*((3*t-parity)/2)-next_parity)/2 \<and>
    (3*((3*t-parity)/2)-next_parity)/2 < 1/2"
  have third: "next_parity \<le> 3*((3*t-parity)/2) \<and>
    3*((3*t-parity)/2) < next_parity+1"
    using safe mahler_first_port_interval by blast
  have expanded: "3*((3*t-parity)/2) = (9*t-3*parity)/2"
    by (simp add: field_simps algebra_simps)
  have low: "3*parity+2*next_parity \<le> 9*t"
    using third[THEN conjunct1] by (simp add: expanded le_divide_eq)
  have high: "9*t < 3*parity+2*next_parity+2"
    using third[THEN conjunct2] by (simp add: expanded divide_less_eq; linarith)
  from refused show False
  proof (elim disjE)
    assume bound: "9*(cell+1) \<le> 150*(3*parity+2*next_parity)"
    have "9*(150*t) < 9*(cell+1)" using cell(2) by simp
    also have "... \<le> 150*(3*parity+2*next_parity)" by (rule bound)
    also have "... \<le> 150*(9*t)" using low by simp
    finally show False by (simp add: mult.assoc)
  next
    assume bound: "150*(3*parity+2*next_parity+2) \<le> 9*cell"
    have "150*(9*t) < 150*(3*parity+2*next_parity+2)" using high by simp
    also have "... \<le> 9*cell" by (rule bound)
    also have "... \<le> 9*(150*t)" using cell(1) by simp
    finally show False by (simp add: mult.assoc)
  qed
qed

ML \<open>
  val checked = @{thms mahler_first_port_interval mahler_second_port_cell_refusal};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Mahler digit port refinement used an untrusted proof";
\<close>

end
