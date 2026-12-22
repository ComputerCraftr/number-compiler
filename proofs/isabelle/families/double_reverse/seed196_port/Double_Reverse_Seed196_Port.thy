theory Double_Reverse_Seed196_Port
  imports Double_Reverse_Seed196_Lists.Double_Reverse_Seed196_Lists
begin

text \<open>The executable list is extracted from the checked cut-151 theorem.
The source theorem, rather than a separately supplied port word, fixes it.\<close>
local_setup \<open>fn lthy =>
  let
    val future = @{thm seed196_cut151_future}
    fun find (Const (@{const_name nth}, _) $ xs $ _) = SOME xs
      | find (a $ b) = (case find a of SOME x => SOME x | NONE => find b)
      | find (Abs (_, _, body)) = find body
      | find _ = NONE
    val xs = the (find (Thm.concl_of future))
    val binding = @{binding rail4_digits}
    val ((_, (_, def)), next) = Local_Theory.define
      ((binding, NoSyn), ((Thm.def_binding binding, []), xs)) lthy
    val _ = if null (Thm_Deps.all_oracles [def]) andalso not (Thm_Deps.has_skip_proof [def])
      then () else error "Untrusted extracted driver"
  in next end
\<close>

definition rail4_port :: "nat \<Rightarrow> nat \<times> nat \<times> nat \<times> nat" where
  "rail4_port k = (threshold5_digit (rail4_digits ! ((11+4*k) mod 384)),
    (rail4_digits ! ((13+4*k) mod 384)) mod 2,
    threshold5_digit (rail4_digits ! ((13+4*k) mod 384)),
    (rail4_digits ! ((14+4*k) mod 384)) mod 5)"

lemma rail4_driver_source:
  "seed196_physical_driver k j = rail4_digits ! ((11+4*k+j) mod 384)"
  using seed196_cut151_future[of "11+4*k+j", THEN conjunct2]
  by (simp add: seed196_driver_source rail4_digits_def add.assoc)

lemma seed196_port_executable:
  "seed196_physical_port k = rail4_port k"
  by (simp add: seed196_physical_port_def rail4_port_def rail4_driver_source add.assoc add.left_commute add.commute)

ML \<open>
  val checked = @{thms rail4_digits_def rail4_port_def rail4_driver_source seed196_port_executable};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted physical port source";
\<close>
end
