theory Double_Reverse_Seed12_Transfer
  imports Double_Reverse_Seed12_Sharp.Double_Reverse_Seed12_Sharp
    Double_Reverse_Seed1_Readout.Double_Reverse_Seed1_Readout
begin

text \<open>The two physical entries have distinct clocks. At the first
Seed 12 return, the Seed 1 word is already 196 ticks into its cycle.
This comparison applies only to the indicated complementary digits.\<close>

lemma shifted_readout:
  assumes left: "l = xs ! (k mod 576)"
    and right: "r = ys ! ((196+k) mod 576)"
    and len: "length ys = 576"
    and shift: "xs = rotate 196 ys"
  shows "l = (r::nat)"
proof -
  have bound: "k mod 576 < length ys" by (simp add: len)
  show ?thesis by (simp only: left right shift nth_rotate[OF bound] len mod_add_right_eq)
qed

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    fun discharge th =
      Thm.implies_elim th (Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of th 1))
        (fn {context,...} => simp_tac (Simplifier.add_simp @{thm rotate_drop_take} context) 1))
    val l = @{thm seed12_cut108_future[THEN conjunct2]}
    val r = @{thm seed1_cut109_future[THEN conjunct2]}
    val rule = @{thm shifted_readout} OF [l,r]
    val fact = discharge (discharge rule)
    val (_, result) = Local_Theory.note ((@{binding aligned_digits}, []), [fact]) lthy
  in result end
\<close>

theorem seed12_cut108_transfer:
  assumes "1576 \<le> t"
  shows "rail_digit True 108 ((reflected_physical_word 2 ^^ t) [2,1]) t =
    rail_digit True 109 ((reflected_physical_word 2 ^^ (t+844)) [1]) (t+844)"
proof -
  obtain k where t: "t = 1576+k" using assms by (auto simp: le_iff_add)
  have clock: "t+844 = 2224+(196+k)" using t by arith
  show ?thesis unfolding clock t using aligned_digits[of k]
    by (simp only: rail_digit_def even_add, simp)
qed

ML \<open>
  val facts = @{thms aligned_digits seed12_cut108_transfer};
  val _ = if Thm.nprems_of @{thm aligned_digits} = 0 andalso
      null (Thm_Deps.all_oracles facts) andalso not (Thm_Deps.has_skip_proof facts)
    then () else error "Untrusted Seed 12 transfer";
\<close>

ML \<open>
  val checked = @{thms shifted_readout
    seed12_cut108_transfer};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted rail facts";
\<close>
end
