using Test, VJLContracts, Nemo, ZZUnits

@testset "ZZUnits" begin
    @test unit_inverse(ZZ(-1)) == -1
    @test_throws ArgumentError unit_inverse(ZZ(2))
end

@testset "ZZUnits contracts" begin
    @test VJLContracts.verify_package(ZZUnits)
    @test isempty(VJLContracts.check_environment(ZZUnits))
end
