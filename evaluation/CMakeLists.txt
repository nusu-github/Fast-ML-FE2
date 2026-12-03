cmake_minimum_required(VERSION 3.15...3.30)
project(${SKBUILD_PROJECT_NAME} LANGUAGES CXX)

include(CheckCXXCompilerFlag)

if(CMAKE_VERSION VERSION_LESS 3.18)
    set(DEV_MODULE Development)
else()
    set(DEV_MODULE Development.Module)
endif()

find_package(Python
    REQUIRED COMPONENTS Interpreter ${DEV_MODULE}
    OPTIONAL_COMPONENTS Development.SABIModule
)

execute_process(
    COMMAND "${Python_EXECUTABLE}" -m nanobind --cmake_dir
    OUTPUT_STRIP_TRAILING_WHITESPACE
    OUTPUT_VARIABLE nanobind_ROOT
)

find_package(nanobind CONFIG REQUIRED)

nanobind_add_module(_cpu_impl cpp/cpu_impl.cpp)
target_compile_features(_cpu_impl PUBLIC cxx_std_20)
set_target_properties(_cpu_impl PROPERTIES CXX_EXTENSIONS OFF)

if(CMAKE_CXX_COMPILER_ID MATCHES "Clang|GNU")
    target_compile_options(_cpu_impl PRIVATE -O3 -ffp-contract=off)
    if(CMAKE_SYSTEM_PROCESSOR MATCHES "^(x86_64|AMD64)$")
        check_cxx_compiler_flag("-mfma" COMPILER_SUPPORTS_MFMA)
        if(COMPILER_SUPPORTS_MFMA)
            target_compile_options(_cpu_impl PRIVATE -mfma)
        endif()
    endif()
elseif(MSVC)
    target_compile_options(_cpu_impl PRIVATE /O2 /fp:precise)
endif()

find_package(OpenMP)
if(OpenMP_CXX_FOUND)
    target_link_libraries(_cpu_impl PRIVATE OpenMP::OpenMP_CXX)
endif()

install(TARGETS _cpu_impl LIBRARY DESTINATION fastmlfe2_eval/estimator)
