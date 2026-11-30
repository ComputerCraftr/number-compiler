theory Antihydra_Arithmetic_Release
  imports Antihydra_Family_Iteration Antihydra_Literal_TM
begin

text \<open>The arithmetic source contract records the total source-eight
orbit and its centered coordinate. The ledger is initialized to zero.
Physical returns and a possible machine halt are separate obligations.\<close>

theorem antihydra_arithmetic_release_contract:
  "antihydra_family_orbit 8 0 = 8 \<and>
   antihydra_family_orbit 8 1 = 12 \<and>
   antihydra_family_orbit 8 2 = 18 \<and>
   antihydra_family_orbit 8 3 = 27 \<and>
   antihydra_family_balance 8 0 0 = 0 \<and>
   (\<forall>H. antihydra_family_step H = H + H div 2) \<and>
   (\<forall>D n. antihydra_family_orbit (D+1) n = mahler_orbit D n + 1)"
proof -
  have two: "antihydra_family_orbit 8 (Suc (Suc 0)) = 18"
    by (simp only: antihydra_family_orbit.simps; simp add: antihydra_family_step_def)
  have three: "antihydra_family_orbit 8 (Suc (Suc (Suc 0))) = 27"
    by (simp only: antihydra_family_orbit.simps; simp add: antihydra_family_step_def)
  have nat_two: "(2::nat) = Suc (Suc 0)" by simp
  have nat_three: "(3::nat) = Suc (Suc (Suc 0))" by simp
  have two': "antihydra_family_orbit 8 2 = 18"
    unfolding nat_two by (rule two)
  have three': "antihydra_family_orbit 8 3 = 27"
    unfolding nat_three by (rule three)
  show ?thesis
  proof (intro conjI allI)
    show "antihydra_family_orbit 8 0 = 8" by simp
    show "antihydra_family_orbit 8 1 = 12"
      by (simp add: antihydra_family_step_def)
    show "antihydra_family_orbit 8 2 = 18" by (rule two')
    show "antihydra_family_orbit 8 3 = 27" by (rule three')
    show "antihydra_family_balance 8 0 0 = 0"
      by (simp add: antihydra_family_balance_def)
    show "antihydra_family_step H = H + H div 2" for H
      by (simp add: antihydra_family_step_def)
    show "antihydra_family_orbit (D+1) n = mahler_orbit D n + 1" for D n
      by (rule antihydra_family_centered_orbit)
  qed
qed

ML \<open>
  val contract = @{thm antihydra_arithmetic_release_contract};
  val expected = @{prop "antihydra_family_orbit 8 0 = 8 \<and>
   antihydra_family_orbit 8 1 = 12 \<and>
   antihydra_family_orbit 8 2 = 18 \<and>
   antihydra_family_orbit 8 3 = 27 \<and>
   antihydra_family_balance 8 0 0 = 0 \<and>
   (\<forall>H. antihydra_family_step H = H + H div 2) \<and>
   (\<forall>D n. antihydra_family_orbit (D+1) n = mahler_orbit D n + 1)"};
  val _ = if Thm.prop_of contract aconv expected
    andalso null (Thm.hyps_of contract) andalso Thm.nprems_of contract = 0
    andalso null (Thm.tpairs_of contract)
    andalso null (Thm_Deps.all_oracles [contract])
    andalso not (Thm_Deps.has_skip_proof [contract]) then ()
    else error "Antihydra arithmetic release contract is not kernel checked";
  val payload = "{\"version\":1,\"family\":\"antihydra\",\"source\":8,\"ledger\":0,\"step\":\"H+H//2\",\"excess_offset\":8,\"centered_offset\":1,\"index\":\"arithmetic\"}\n";
  val _ = Export.export @{theory}
    (Path.explode_binding0 "antihydra-arithmetic-v1.json") [XML.Text payload];
\<close>

end
