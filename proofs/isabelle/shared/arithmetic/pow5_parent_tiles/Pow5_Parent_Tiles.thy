theory Pow5_Parent_Tiles imports Main begin

text \<open>A parent block has three physical decimal places. The quotient
  by 200 is the complete upper port. The remainder and actual lower
  carry determine the ordered three-place successor, including zeros.\<close>

lemma pow5_tile_ports:
  fixes h r i :: nat
  assumes "h < 5" "r < 200" "i < 5"
  shows "5 * (200 * h + r) + i = 1000 * h + (5 * r + i)"
    and "5 * r + i < 1000"
    and "(5 * (200 * h + r) + i) div 1000 = h"
    and "(5 * (200 * h + r) + i) mod 1000 = 5 * r + i"
proof -
  have eq: "5 * (200 * h + r) + i = (5 * r + i) + h * 1000" by algebra
  have bd: "5 * r + i < 1000" using assms by linarith
  show "5 * (200 * h + r) + i = 1000 * h + (5 * r + i)" by algebra
  show "5 * r + i < 1000" by (rule bd)
  show "(5 * (200 * h + r) + i) div 1000 = h" by (subst eq, subst div_mult_self1, simp, subst div_less[OF bd], simp)
  show "(5 * (200 * h + r) + i) mod 1000 = 5 * r + i" by (subst eq, subst mod_mult_self1, rule mod_less[OF bd])
qed

lemma pow5_tile_prefix:
  fixes upper lower carry outlet digit :: nat
  assumes "5 * lower + carry = digit + 1000 * outlet"
  shows "5 * (1000 * upper + lower) + carry = 1000 * (5 * upper + outlet) + digit"
  using assms by (simp add: algebra_simps; linarith)

text \<open>The multiplication runs from low to high. Each new upper
  response therefore acts on the left of the accumulated lower product.\<close>
lemma pow5_ordered_handoff:
  fixes lower upper :: "'a::monoid_mult list"
  shows "fold (*) (rev upper) (prod_list lower) = prod_list (upper @ lower)"
proof (induction upper)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  then show ?case by (simp add: mult.assoc)
qed

ML \<open>
  val checked = @{thms pow5_tile_ports pow5_tile_prefix pow5_ordered_handoff};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked) then ()
    else error "Pow5 tile theorem depends on an oracle";
\<close>
end
