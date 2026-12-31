compiler := env("PRISM", `command -v prism || echo prism`)
backend := env("PRISM_SCC_BACKEND", "1")

# The installed image made by just standalone.
host := "${PRISM_HOST:-target/standalone/bin/prism}"
regression := "python3 scripts/regression.py"
