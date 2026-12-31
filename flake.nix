{
  description = "Prism compiler dev shell and package";

  # Substitute the LLVM/toolchain/package closure from the project's binary cache
  # so a contributor's first `nix develop`/`nix build` fetches instead of building.
  # Optional: a cache miss or outage only falls back to building, never breaks.
  nixConfig = {
    extra-substituters = [ "https://prism-lang.cachix.org" ];
    extra-trusted-public-keys = [ "prism-lang.cachix.org-1:QGPdkYkeJDrHd7shaXgb5eLsq8LGy0XmQxzKsChlnI0=" ];
  };

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  outputs = { self, nixpkgs }:
    let
      targets = {
        aarch64-darwin = "aarch64-apple-darwin";
        aarch64-linux = "aarch64-unknown-linux-gnu";
        x86_64-linux = "x86_64-unknown-linux-gnu";
      };
      each = nixpkgs.lib.genAttrs (builtins.attrNames targets);
      seed = builtins.fromJSON (builtins.readFile ./compiler/bootstrap.json);
      tools = pkgs: [ pkgs.python3 pkgs.llvmPackages_22.clang pkgs.llvmPackages_22.llvm ];
    in {
      packages = each (system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          target = targets.${system};
          archive = pkgs.fetchurl {
            url = "https://github.com/sdiehl/prism/releases/download/v${seed.version}/prism-${seed.version}-${target}.tar.gz";
            sha256 = seed.sha256.${target};
          };
          prism = pkgs.stdenv.mkDerivation {
            pname = "prism";
            version = pkgs.lib.removeSuffix "\n" (builtins.readFile ./compiler/compiler-version);
            src = pkgs.lib.fileset.toSource {
              root = ./.;
              fileset = pkgs.lib.fileset.unions [
                (pkgs.lib.fileset.difference ./compiler (pkgs.lib.fileset.maybeMissing ./compiler/target))
                ./packages/compiler-lean/src
              ];
            };
            sourceRoot = "source/compiler";
            nativeBuildInputs = tools pkgs ++ [ pkgs.makeWrapper ]
              ++ pkgs.lib.optional pkgs.stdenv.isLinux pkgs.patchelf;
            dontConfigure = true;
            buildPhase = ''
              export HOME="$TMPDIR/home"
              mkdir -p "$HOME" previous/bin
              tar -xzf ${archive} --strip-components=1 -C previous/bin prism-${seed.version}-${target}/prism
              ${pkgs.lib.optionalString pkgs.stdenv.isLinux ''
                patchelf --set-interpreter "$(cat "$NIX_CC/nix-support/dynamic-linker")" \
                  --set-rpath "${pkgs.lib.makeLibraryPath [ pkgs.stdenv.cc.cc.lib pkgs.glibc ]}" previous/bin/prism
              ''}
              python3 scripts/successor.py build "$PWD/previous" "$PWD/image"
            '';
            installPhase = ''
              install -Dm755 image/bin/prism "$out/bin/prism"
              wrapProgram "$out/bin/prism" --prefix PATH : "${pkgs.lib.makeBinPath (tools pkgs)}"
              "$out/bin/prism" --version
            '';
            meta.mainProgram = "prism";
          };
        in { inherit prism; default = prism; });

      devShells = each (system:
        let pkgs = nixpkgs.legacyPackages.${system};
        in {
          default = pkgs.mkShell {
            packages = tools pkgs ++ [ pkgs.just pkgs.z3 ];
          };
        });
      apps = each (system: {
        default = { type = "app"; program = "${self.packages.${system}.prism}/bin/prism"; };
      });
    };
}
